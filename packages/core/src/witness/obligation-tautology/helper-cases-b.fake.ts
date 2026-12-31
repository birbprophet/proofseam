import {
  CIRCULAR,
  type Code,
  UNRESOLVED,
  VACUOUS,
} from "./shared.fake.ts";

export const HELPER_CASES_B: ReadonlyArray<
  readonly [name: string, source: string, expected: ReadonlyArray<Code>]
> = [
  [
    "exported-wrapper-escapes-alias-before-spread-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const mutate: (x: any) => void;
export const bad = (options: any) => {
  const alias = options;
  mutate(alias);
  return checkTape({ maxShrinks: 40, ...options });
};`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-spreads-options-inner-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export const bad = (options: any) =>
  checkTape({ maxShrinks: 40, ...options.inner });`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-called-locally-with-vacuous-prop",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export const provesFor = (options: any) =>
  checkTape({ maxShrinks: 40, ...options });
provesFor({ gen: (t: any) => t.int(0, 9), prop: () => true });`,
    [VACUOUS],
  ],
  [
    "exported-wrapper-computed-key-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const key: string;
export const bad = (options: any) =>
  checkTape({ [key]: () => true, ...options });`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-proto-key-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const proto: any;
export const bad = (options: any) =>
  checkTape({ maxShrinks: 40, ...options, __proto__: proto });`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-extra-arg-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export const bad = (options: any, extra: any) =>
  checkTape({ maxShrinks: 40, ...options }, extra);`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-nested-closure-borrows-param-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export const bad = (options: any) => {
  const g = () => checkTape({ maxShrinks: 40, ...options });
  return g;
};`,
    [UNRESOLVED],
  ],
  [
    "closure-mutated-spy-counters-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const holds = (ok: boolean, msg: string) =>
  ok ? Effect.void : Effect.fail(msg);
const spyEvents = () => {
  const calls = { retrieve: [] as Array<string>, record: 0, refund: 0 };
  return {
    calls,
    events: {
      refund: () => Effect.sync(() => { calls.refund += 1; }),
      retrieve: (id: string) => Effect.sync(() => { calls.retrieve.push(id); }),
      record: () => Effect.sync(() => { calls.record += 1; }),
    },
  };
};
declare const serve: (events: any) => Effect.Effect<void>;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: () =>
    Effect.gen(function* () {
      const spy = spyEvents();
      yield* serve(spy.events);
      yield* holds(
        spy.calls.retrieve.length === 0 &&
          spy.calls.record === 0 &&
          spy.calls.refund === 0,
        "side effect"
      );
    }),
});`,
    [],
  ],
  [
    "unmutated-spy-counter-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
declare const serve: (fn: () => void) => Effect.Effect<void>;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: () =>
    Effect.gen(function* () {
      const calls = { record: 0 };
      yield* serve(() => {});
      assert(calls.record === 0);
    }),
});`,
    [VACUOUS],
  ],
  [
    "spy-counter-self-comparison-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
declare const serve: (fn: () => void) => Effect.Effect<void>;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: () =>
    Effect.gen(function* () {
      const calls = { record: 0 };
      yield* serve(() => { calls.record += 1; });
      assert(calls.record === calls.record);
    }),
});`,
    [VACUOUS],
  ],
  [
    "roaming-from-earlier-test-does-not-poison-closure-spy-holds-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const holds = (ok: boolean, msg: string) =>
  ok ? Effect.void : Effect.fail(msg);
declare const run: (x: any, cb: any) => Effect.Effect<void>;
declare const first: (x: any) => void;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    const w: Record<string, unknown> = { a: {} };
    w[x] = 1;
    first(w);
  },
});
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (expectedTarget: number) =>
    Effect.gen(function* () {
      const calls: Array<{ readonly target: number }> = [];
      const neon = { asked: false };
      const askedNeon = () => neon.asked;
      yield* run(
        { search: (q: any) => { calls.push({ target: q.target }); } },
        () => { neon.asked = true; }
      );
      yield* holds(
        !askedNeon() && calls.length === 1 && calls[0]?.target === expectedTarget,
        "target mismatch"
      );
    }),
});`,
    [],
  ],
  [
    "roaming-from-earlier-test-does-not-poison-seentemps-holds-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const holds = (ok: boolean, msg: string) =>
  ok ? Effect.void : Effect.fail(msg);
const getTemp = (sql: string): string | undefined =>
  /SET temp_directory='([^']+)';/u.exec(sql)?.[1];
declare const serve: (cb: (sql: string) => void) => Effect.Effect<void>;
declare const first: (x: any) => void;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    const w: Array<any> = [() => {}];
    w.length = 0;
    first(w);
    getTemp((w[0] ?? "") as string);
    assert(x > 0);
  },
});
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: () =>
    Effect.gen(function* () {
      const seenTemps: Array<string> = [];
      const runOnce = () => {
        let stepIndex = 0;
        return serve((sql) => {
          const runTemp = getTemp(sql);
          if (stepIndex === 0 && runTemp !== undefined) seenTemps.push(runTemp);
          stepIndex += 1;
        });
      };
      yield* runOnce();
      yield* runOnce();
      yield* holds(
        seenTemps.length === 2 && seenTemps[0] !== seenTemps[1],
        "reused temp"
      );
    }),
});`,
    [],
  ],
  [
    "roaming-does-not-hide-unmutated-calls-length-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
declare const first: (x: any) => void;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    const w: Record<string, unknown> = { a: {} };
    w[x] = 1;
    first(w);
  },
});
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: () =>
    Effect.gen(function* () {
      const calls: Array<string> = [];
      assert(calls.length === 0);
    }),
});`,
    [VACUOUS],
  ],
  [
    "story-ignores-helper-after-shell-with-roaming-valid",
    `import { expect } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
declare const makeStory: (x: number) => any;
declare const makePlace: () => any;
const PLACES = [makePlace(), makePlace()];
checkTape({
  gen: (t: any) => {
    const w: Record<string, unknown> = { a: PLACES };
    w[t.int(0, 1)] = 1;
    return w;
  },
  prop: (x: any) => {
    const story = makeStory(x);
    const shell = (ev: any) => {
      for (const cmd of story.pending) story.keepPending(cmd.command);
      story.send(ev);
    };
    const ignores = (epoch: number) => {
      const { model, pending } = story;
      shell(epoch);
      expect(story.model).toStrictEqual(model);
      expect(story.pending).toHaveLength(pending.length);
    };
    ignores(0);
  },
});`,
    [],
  ],
  [
    "story-ignores-helper-without-shell-circular",
    `import { expect } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
declare const makeStory: (x: number) => any;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    const story = makeStory(x);
    const ignores = () => {
      const { model } = story;
      expect(story.model).toStrictEqual(model);
    };
    ignores();
  },
});`,
    [CIRCULAR],
  ],
  [
    "expect-button-fresh-opts-with-roaming-valid",
    `import { expect } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
declare const makePlay: (x: number) => any;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) =>
    Effect.gen(function* () {
      const play = makePlay(x);
      const w: Record<string, unknown> = { a: () => {} };
      w[x] = 1;
      play.send(w);
      const isButton = (p: any, at: any) => p.root.all(at).length > 0;
      const expectButton = (
        p: any,
        at: any,
        opts: { readonly disabled: boolean; readonly loading?: boolean }
      ) => {
        const nodes = p.root.all(at);
        expect(nodes.length).toBeGreaterThan(0);
        expect(nodes[0].disabled === true).toBe(opts.disabled);
        if (opts.loading !== undefined) {
          expect(nodes[0].loading === true).toBe(opts.loading);
        }
      };
      if (isButton(play, "confirm")) {
        expectButton(play, "confirm", { disabled: false, loading: false });
      }
    }),
});`,
    [],
  ],
  [
    "expect-button-self-comparison-with-roaming-vacuous",
    `import { expect } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
declare const makePlay: (x: number) => any;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) =>
    Effect.gen(function* () {
      const play = makePlay(x);
      const w: Record<string, unknown> = { a: () => {} };
      w[x] = 1;
      play.send(w);
      const expectButton = (opts: { readonly loading?: boolean }) => {
        expect(opts.loading).toBe(opts.loading);
      };
      expectButton({ loading: false });
    }),
});`,
    [VACUOUS],
  ],
  [
    "roaming-coercion-hook-valueof-still-unresolved",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
declare const f: (x: number) => any;
fc.assert(
  fc.property(fc.integer(), fc.integer(), (target, other) => {
    const o = { valueOf() { m.r = other; return 1; } };
    const w: Record<string, any> = { a: o };
    w[f(1)] = 0;
    const m = { r: target };
    +w.a;
    assert(m.r === target);
  })
);`,
    [UNRESOLVED],
  ],
  [
    "fn-valueof-late-target-still-unresolved",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(fc.integer(), fc.integer(), (target, other) => {
    const o: any = () => 0;
    o.valueOf = () => { m.r = other; return 1; };
    const m = Object.assign({}, { r: target });
    assert.equal(o, 1);
    assert(m.r === target);
  })
);`,
    [UNRESOLVED],
  ],
  [
    "hidden-container-escape-still-unresolved",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
declare const f: (x: any) => any;
fc.assert(
  fc.property(fc.integer(), fc.integer(), (target, other) => {
    const m = { r: target };
    const w: Record<string, any> = { a: m };
    w[f(1)] = 0;
    f(w);
    assert(m.r === target);
  })
);`,
    [UNRESOLVED],
  ],
  [
    "closure-coalesce-roaming-alias-still-unresolved",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
declare const f2: (x: any) => any;
declare const run: (g: () => void) => void;
fc.assert(
  fc.property(fc.integer(), fc.integer(), (target, _other) => {
    const m = { r: target };
    let t: any = { r: 0 };
    const z = f2(5);
    const g = () => {
      f2(t ?? 1);
    };
    t = m;
    run(g);
    assert(m.r === target);
  })
);`,
    [UNRESOLVED],
  ],
  [
    "regex-exec-with-tostring-hook-still-unresolved",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
declare const f: (x: number) => any;
fc.assert(
  fc.property(fc.integer(), fc.integer(), (target, other) => {
    const o = { toString() { m.r = other; return "a"; } };
    const w: Record<string, any> = { a: o };
    w[f(1)] = 0;
    const m = { r: target };
    /a/u.exec(w.a);
    assert(m.r === target);
  })
);`,
    [UNRESOLVED],
  ],
  [
    "array-join-coercion-not-circular",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(fc.integer(), fc.integer(), (target, other) => {
    const o: any = [];
    o.join = () => {
      m.r = other;
      return "1";
    };
    const m = { r: target };
    assert.equal(o, "1");
    assert(m.r === target);
  })
);`,
    [],
  ],
  [
    "late-closure-write-wander-still-unresolved",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
declare const run: (x: any) => void;
fc.assert(
  fc.property(fc.integer(), fc.integer(), (target, other) => {
    let t: any = { r: 0 };
    const g = () => {
      t.r = other;
    };
    run(g);
    const m = { r: target };
    t = m;
    run(1);
    assert(m.r === target);
  })
);`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-indirect-call-unresolved",
    `import { it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
export function run(o: any) {
  return checkTape({ ...o });
}
it.effect("test", () =>
  run.call(null, { gen: () => 1, prop: () => Effect.void })
);`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-indirect-apply-unresolved",
    `import { it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
export function run(o: any) {
  return checkTape({ ...o });
}
it.effect("test", () =>
  run.apply(null, [{ gen: () => 1, prop: () => Effect.void }])
);`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-indirect-bind-unresolved",
    `import { it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
export function run(o: any) {
  return checkTape({ ...o });
}
it.effect("test", () =>
  run.bind(null)({ gen: () => 1, prop: () => Effect.void })
);`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-indirect-foreach-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
export function run(o: any) {
  return checkTape({ ...o });
}
[{ gen: () => 1, prop: () => Effect.void }].forEach(run);`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-arguments-mutation-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
export function run(o: any) {
  arguments[0].prop = () => Effect.void;
  return checkTape({ ...o });
}`,
    [UNRESOLVED],
  ],
  [
    "unrelated-join-key-does-not-make-constant-live-plus",
    `import * as fc from "fast-check";
fc.assert(
  fc.property(fc.integer(), (x) => {
    const a = { join: 1 };
    +x;
    return true;
  })
);`,
    [VACUOUS],
  ],
  [
    "unrelated-join-key-does-not-make-constant-live-string",
    `import * as fc from "fast-check";
fc.assert(
  fc.property(fc.integer(), (x) => {
    const a = { join: 1 };
    String(x);
    return true;
  })
);`,
    [VACUOUS],
  ],
  [
    "plain-roaming-keeps-unescaped-object-provenance-console",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(fc.integer(), (x) => {
    const w: any = { a: {} };
    w[x] = 1;
    console.log(w);
    const m = { r: x };
    console.log(1);
    assert(m.r === x);
  })
);`,
    [CIRCULAR],
  ],
];
