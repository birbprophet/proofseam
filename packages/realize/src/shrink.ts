import { TaggedValue } from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";
import * as O from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";
import * as fc from "fast-check";

type TV = TaggedValue;

const isTaggedValue = S.is(TaggedValue);
const entryOrder: Order.Order<readonly [string, TV]> = Order.mapInput(
  Order.String,
  ([k]) => k
);
const noneValue = (): fc.Value<TV> => new fc.Value({ _tag: "none" }, undefined);
const boolArb = fc.boolean();
const bigIntArb = fc.bigInt();
const strArb = fc.string();

function* emptyShrink(): Generator<fc.Value<TV>, void, unknown> {}

function* singleShrink(
  value: fc.Value<TV>
): Generator<fc.Value<TV>, void, unknown> {
  yield value;
}

function* mapShrinks<T>(
  values: IteratorObject<fc.Value<T>>,
  map: (value: fc.Value<T>) => fc.Value<TV>
): Generator<fc.Value<TV>, void, unknown> {
  for (const value of values) yield map(value);
}

function* joinShrinks(
  first: IteratorObject<fc.Value<TV>>,
  second: IteratorObject<fc.Value<TV>>
): Generator<fc.Value<TV>, void, unknown> {
  yield* first;
  yield* second;
}

const shrinkVariant = (value: TV): IteratorObject<fc.Value<TV>> => {
  if (value._tag === "struct") {
    const entries = Arr.sort(Rec.toEntries(value.value), entryOrder);
    if (entries.length === 0) return emptyShrink();
    const model: Record<string, fc.Arbitrary<TV>> = {};
    const sorted: Record<string, TV> = {};
    for (const [k, item] of entries) {
      model[k] = taggedValueArbitrary;
      sorted[k] = item;
    }
    return mapShrinks(
      fc.record(model).shrink(sorted, undefined),
      (next) => new fc.Value({ _tag: "struct", value: next.value }, undefined)
    );
  }
  if (value._tag === "bool") {
    return mapShrinks(
      boolArb.shrink(value.value, undefined),
      (next) => new fc.Value({ _tag: "bool", value: next.value }, undefined)
    );
  }
  if (value._tag === "int") {
    return mapShrinks(
      bigIntArb.shrink(BigInt(value.value), undefined),
      (next) =>
        new fc.Value({ _tag: "int", value: String(next.value) }, undefined)
    );
  }
  if (value._tag === "str") {
    return mapShrinks(
      strArb.shrink(value.value, undefined),
      (next) => new fc.Value({ _tag: "str", value: next.value }, undefined)
    );
  }
  if (value._tag === "bytes") {
    const pairs = O.getOrElse(Str.match(/../gu)(value.value), () => []);
    if (pairs.length === 0) return emptyShrink();
    return mapShrinks(
      fc.integer({ min: 0, max: pairs.length }).shrink(pairs.length, undefined),
      (n) =>
        new fc.Value(
          {
            _tag: "bytes",
            value: Arr.join(pairs.slice(0, n.value), ""),
          },
          undefined
        )
    );
  }
  if (value._tag === "list" || value._tag === "tuple") {
    const tag = value._tag;
    return mapShrinks(
      fc.array(taggedValueArbitrary).shrink([...value.value], undefined),
      (next) => new fc.Value({ _tag: tag, value: next.value }, undefined)
    );
  }
  return emptyShrink();
};

class TaggedValueArbitrary extends fc.Arbitrary<TV> {
  override generate(): fc.Value<TV> {
    return noneValue();
  }
  override canShrinkWithoutContext(value: unknown): value is TV {
    return isTaggedValue(value);
  }
  override shrink(value: TV): IteratorObject<fc.Value<TV>> {
    if (value._tag === "none") return emptyShrink();
    return joinShrinks(singleShrink(noneValue()), shrinkVariant(value));
  }
}

const taggedValueArbitrary: fc.Arbitrary<TV> = new TaggedValueArbitrary();

export const shrinkTaggedValue = (input: {
  readonly initial: TV;
  readonly predicate: (candidate: TV) => E.Effect<boolean>;
  readonly maxAttempts?: number;
}) =>
  E.gen(function* () {
    const max = input.maxAttempts ?? 256;
    let current = input.initial;
    let attempts = 0;
    const tryCandidates = (
      iter: Iterator<fc.Value<TV>>
    ): E.Effect<O.Option<TV>> =>
      E.suspend(() => {
        if (attempts >= max) return E.succeedNone;
        const step = iter.next();
        if (step.done === true) return E.succeedNone;
        attempts += 1;
        return E.flatMap(input.predicate(step.value.value), (ok) =>
          ok ? E.succeedSome(step.value.value) : tryCandidates(iter)
        );
      });
    let active = true;
    yield* E.whileLoop({
      while: () => active && attempts < max,
      body: () =>
        E.map(
          tryCandidates(
            taggedValueArbitrary.shrink(current, undefined)[Symbol.iterator]()
          ),
          (improved) => {
            if (O.isSome(improved)) {
              current = improved.value;
            } else {
              active = false;
            }
          }
        ),
      step: () => undefined,
    });
    return { value: current, attempts };
  });
