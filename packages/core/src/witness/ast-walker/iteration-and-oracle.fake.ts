import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { type AstWalkControl, walkAst } from "../ast-walker.ts";
import {
  astWalkerOps,
  iterableOf,
  RS_FILE,
  RUST_PATHS,
  TIMEOUT,
  TS_BINDINGS,
  TS_FILE,
  TS_HEADERS,
  TS_IMPORTS,
  TS_LOCALS,
  TS_NESTS,
  TS_SHADOWS,
  TS_TYPE_KEYS,
} from "./fixtures.fake.ts";

const { gate } = astWalkerOps;

export const registerIterationAndOracle = (): void => {
  it.effect(
    "judges a name in any binding or type position by the module that supplies it",
    () =>
      Effect.gen(function* () {
        const ts = yield* exhaustive({
          axes: {
            render: TS_BINDINGS,
            module: ["@acme/governed", "./rates"] as const,
            name: ["RATE", "rate", "config"] as const,
          },
          prop: ({ render, module, name }) =>
            Effect.sync(() => {
              const source = `import { ${name} } from "${module}"; ${render(name)}`;
              const { accepted, violations } = gate(TS_FILE, source);
              assert.strictEqual(
                accepted,
                module === "@acme/governed",
                `${source}: ${JSON.stringify(violations)}`
              );
            }),
        });
        assert.strictEqual(ts._tag, "Passed", JSON.stringify(ts));
        const scoped = yield* exhaustive({
          axes: {
            nest: TS_NESTS,
            bind: TS_IMPORTS,
            use: TS_TYPE_KEYS,
            module: ["@acme/governed", "./rates"] as const,
          },
          prop: ({ nest, bind, use, module }) =>
            Effect.sync(() => {
              const source = nest(bind("RATE", module), use("RATE"));
              const { accepted, violations } = gate(TS_FILE, source);
              assert.strictEqual(
                accepted,
                module === "@acme/governed",
                `${source}: ${JSON.stringify(violations)}`
              );
            }),
        });
        assert.strictEqual(scoped._tag, "Passed", JSON.stringify(scoped));
        const shadowed = yield* exhaustive({
          axes: {
            header: TS_HEADERS,
            shadow: TS_SHADOWS,
            module: ["@acme/governed", "./rates"] as const,
          },
          prop: ({ header, shadow, module }) =>
            Effect.sync(() => {
              const body = header("{ [RATE]: number }", shadow);
              const source = `import { RATE } from "${module}"; ${body}`;
              const { accepted, violations } = gate(TS_FILE, source);
              assert.strictEqual(
                accepted,
                module === "@acme/governed",
                `${source}: ${JSON.stringify(violations)}`
              );
            }),
        });
        assert.strictEqual(shadowed._tag, "Passed", JSON.stringify(shadowed));
        const local = yield* exhaustive({
          axes: {
            render: TS_LOCALS,
            module: ["@acme/governed", "./rates"] as const,
          },
          prop: ({ render, module }) =>
            Effect.sync(() => {
              const source = render("RATE", module);
              const { accepted, violations } = gate(TS_FILE, source);
              assert.strictEqual(
                accepted,
                module === "@acme/governed",
                `${source}: ${JSON.stringify(violations)}`
              );
            }),
        });
        assert.strictEqual(local._tag, "Passed", JSON.stringify(local));
        const rs = yield* exhaustive({
          axes: {
            render: RUST_PATHS,
            module: ["crate::config", "crate::fees"] as const,
            imported: [false, true] as const,
          },
          prop: ({ render, module, imported }) =>
            Effect.sync(() => {
              const source = imported
                ? `use ${module}::RATE; ${render("RATE")}`
                : render(`${module}::RATE`);
              const { accepted, violations } = gate(RS_FILE, source);
              assert.strictEqual(
                accepted,
                module === "crate::config",
                `${source}: ${JSON.stringify(violations)}`
              );
            }),
        });
        assert.strictEqual(rs._tag, "Passed", JSON.stringify(rs));
      }),
    TIMEOUT
  );

  it.effect(
    "matches recursive iteration on live children and late-bound handlers",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            form: ["array", "iterable", "custom"] as const,
            depth: [0, 1, 4],
            width: [0, 2, 5],
            mode: [
              "replace",
              "grow",
              "shrink",
              "missing",
              "getter",
              "receiver",
              "next",
              "bind",
              "install",
              "stop",
              "error",
            ] as const,
          },
          prop: ({ form, depth, width, mode }) =>
            Effect.sync(() => {
              const run = (recursive: boolean) => {
                const events: Array<string> = [];
                const entry = (node: string) => ({ node, edge: node });
                const live = [entry("A"), entry("B")];
                let replaceNext = () => {};
                if (mode === "missing") {
                  live.length = 1;
                  live.length = 2;
                }
                if (mode === "getter")
                  Object.defineProperty(live, 1, {
                    get() {
                      events.push("getter");
                      throw new RangeError("second");
                    },
                  });
                const tree = new Map([
                  ["root", live],
                  ["A", Arr.makeBy(width, (i) => entry(`leaf${i}`))],
                ]);
                let root = "root";
                for (let i = 0; i < depth; i += 1) {
                  const parent = `wrap${i}`;
                  tree.set(parent, [entry(root), entry("B")]);
                  root = parent;
                }
                const entriesOf = (node: string) => {
                  const children = tree.get(node) ?? [];
                  if (mode === "bind" && node === "root") {
                    const siblings = [
                      { node: "A", edge: "0" },
                      { node: "unknown", edge: "1" },
                    ];
                    if (form === "array") return siblings;
                    const raw = siblings.values();
                    const done = () => ({ done: true });
                    const next = Object.assign(() => raw.next(), {
                      bind: () => done,
                      call: done,
                      apply: done,
                    });
                    Object.defineProperty(siblings, Symbol.iterator, {
                      value: () => ({ next }),
                    });
                    return siblings;
                  }
                  if (mode === "next" && node === "root" && form !== "array") {
                    const iterator = children[Symbol.iterator]();
                    Object.defineProperty(children, Symbol.iterator, {
                      value: () => iterator,
                    });
                    replaceNext = () => {
                      iterator.next = () => ({ done: true, value: undefined });
                    };
                    return children;
                  }
                  if (form === "array") return children;
                  Object.defineProperty(children, Symbol.iterator, {
                    value: function* () {
                      try {
                        for (let i = 0; i < children.length; i += 1) {
                          events.push(`read ${node} ${i}`);
                          yield children[i];
                        }
                      } finally {
                        events.push(`close ${node}`);
                      }
                    },
                  });
                  return children;
                };
                const childrenOf = (node: string) => {
                  const entries = entriesOf(node);
                  return form === "iterable" ? iterableOf(entries) : entries;
                };
                const callbacks = {
                  A(): AstWalkControl | void {
                    events.push("A");
                    if (mode === "replace") live[1] = entry("unknown");
                    if (mode === "grow") live.push(entry("unknown"));
                    if (mode === "shrink") live.pop();
                    if (mode === "receiver") this.B();
                    if (mode === "next") replaceNext();
                    if (mode === "stop") return "stop";
                    if (mode === "error") throw new Error("handler");
                  },
                  B() {
                    events.push("B");
                  },
                };
                const handlers: Partial<typeof callbacks> =
                  mode === "install" ? { B: callbacks.B } : callbacks;
                const visit = (node: string, parent: string | undefined) => {
                  events.push(`visit ${node} ${parent}`);
                  if (mode === "install" && node === "A")
                    handlers.A = () => {
                      events.push("installed");
                    };
                };
                const unknown: Array<string> = [];
                const reference = (node: string, parent?: string) => {
                  if (node === "unknown") {
                    unknown.push(node);
                    return;
                  }
                  visit(node, parent);
                  if (
                    (node === "A" || node === "B") &&
                    handlers[node]?.() === "stop"
                  )
                    return;
                  for (const child of childrenOf(node))
                    reference(child.node, node);
                };
                try {
                  if (recursive) {
                    reference(root);
                    return { events, ok: unknown.length === 0, unknown };
                  }
                  const result = walkAst<string>({
                    root,
                    handlers,
                    adapter: {
                      childrenOf,
                      kindOf: (node) =>
                        node === "unknown" || node === "A" || node === "B"
                          ? node
                          : "tree",
                      locationOf: () => ({}),
                    },
                    classification: {
                      handled: new Set(["A", "B"]),
                      traverseChildren: new Set(["tree"]),
                      provenInert: new Set(),
                    },
                    onVisit: (node, _, ctx) => visit(node, ctx.parent),
                  });
                  return {
                    events,
                    ok: result.ok,
                    unknown: Arr.map(result.unhandled, (u) => u.node),
                  };
                } catch (error) {
                  return {
                    events,
                    error: error instanceof Error ? error.name : String(error),
                  };
                }
              };
              assert.deepStrictEqual(run(false), run(true));
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );

  it.effect(
    "matches closed-form counts on deep and wide trees",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { shape: ["deep", "wide"] as const, iterable: [false, true] },
          prop: ({ shape, iterable }) =>
            Effect.sync(() => {
              const deep = shape === "deep";
              const size = deep ? 100_000 : 500_000;
              const entry = (node: number) => ({ node, edge: "child" });
              let count = 0;
              let maxDepth = 0;
              const result = walkAst<number>({
                root: 0,
                adapter: {
                  childrenOf: (node) => {
                    const entries = () => {
                      if (deep) return node < size ? [entry(node + 1)] : [];
                      return node === 0
                        ? Arr.makeBy(size, (i) => entry(i + 1))
                        : [];
                    };
                    const items = entries();
                    return iterable ? iterableOf(items) : items;
                  },
                  kindOf: () => "tree",
                  locationOf: () => ({}),
                },
                classification: {
                  handled: new Set(),
                  traverseChildren: new Set(["tree"]),
                  provenInert: new Set(),
                },
                onVisit: (node, _, ctx) => {
                  if (node === count) count += 1;
                  maxDepth = Math.max(maxDepth, ctx.depth);
                },
              });
              assert.isTrue(result.ok);
              assert.strictEqual(count, size + 1);
              assert.strictEqual(result.visitedCount, size + 1);
              assert.strictEqual(maxDepth, deep ? size : 1);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );
};
