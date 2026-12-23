import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const AXIOMS = ["ax0", "ax1", "ax2", "ax3"] as const;
const KINDS = ["theorem", "sum", "mutual", "definition"] as const;
interface Node {
  readonly kind: (typeof KINDS)[number];
  readonly deps: ReadonlyArray<number>;
}

const PRELUDE = `${Arr.join(
  Arr.map(AXIOMS, (a, i) => `axiom ${a} : ${String(i)} = ${String(i)}`),
  "\n"
)}
theorem keep {a b : Prop} (_ : a) (h : b) : b := h
def Tag {p : Prop} (_ : p) : Type := Unit
`;

const proofOf = (nodes: ReadonlyArray<Node>, dep: number): string => {
  if (dep < AXIOMS.length) return AXIOMS[dep] ?? "ax0";
  const id = String(dep);
  switch (nodes[dep - AXIOMS.length]?.kind) {
    case "sum":
      return `(rfl : N${id}.bare = N${id}.bare)`;
    case "mutual":
      return `(rfl : L${id}.bare = L${id}.bare)`;
    case "definition":
      return `(rfl : d${id} = d${id})`;
    case "theorem":
    case undefined:
      return `n${id}`;
  }
};

const render = (nodes: ReadonlyArray<Node>, node: Node, index: number) => {
  const id = String(index + AXIOMS.length);
  const uses = Arr.map(node.deps, (dep) => proofOf(nodes, dep));
  const guard = (base: string) =>
    Arr.reduce(uses, base, (acc, p) => `keep ${p} (${acc})`);
  const body = guard("True.intro");
  const field = `(tag : Tag (${body}))`;
  switch (node.kind) {
    case "theorem":
      return `theorem n${id} : True := ${body}`;
    case "definition":
      return `def d${id} : { _n : Nat // ${id} = ${id} } := ⟨0, ${guard(`(rfl : ${id} = ${id})`)}⟩`;
    case "sum":
      return `inductive N${id} where\n  | bare\n  | loaded ${field}`;
    case "mutual":
      return `mutual\ninductive L${id} where\n  | bare\n  | next (r : R${id})\ninductive R${id} where\n  | loaded ${field}\n  | back (l : L${id})\nend`;
  }
};

const reach = (nodes: ReadonlyArray<Node>, dep: number): Set<string> =>
  dep < AXIOMS.length
    ? new Set([AXIOMS[dep] ?? ""])
    : new Set(
        Arr.flatMap(nodes[dep - AXIOMS.length]?.deps ?? [], (d) => [
          ...reach(nodes, d),
        ])
      );

const sorted = (xs: Iterable<string>) => Arr.sort(xs, Order.String);

const audit = (dir: string, expectedAxioms: ReadonlyArray<string>) =>
  Effect.flatMap(V.VerifierBackend, (backend) =>
    backend.auditModule({
      moduleName: "Sample",
      specHash: "unpinned",
      sourcePath: "Sample.lean",
    })
  ).pipe(
    Effect.provide(
      V.makeLean4VerifierLayer({
        projectDir: dir,
        workspaceDir: dir,
        sandboxMode: "auto",
        expectedAxioms,
      }).pipe(Layer.provide(NodeServices.layer))
    ),
    Effect.result
  );

it.live(
  "attributes exactly the reachable axioms and refuses undeclared ones",
  () =>
    Effect.scoped(
      Effect.gen(function* () {
        const nodes: Array<Node> = [
          { kind: "sum", deps: [0] },
          { kind: "theorem", deps: [4] },
          { kind: "mutual", deps: [1] },
          { kind: "theorem", deps: [6] },
          { kind: "definition", deps: [2] },
          { kind: "theorem", deps: [8, 5] },
          { kind: "theorem", deps: [] },
        ];
        const verdict = yield* checkTape({
          seed: 0xa1_0c5,
          runs: 60,
          gen: (t) => ({
            kind: t.pick(KINDS) ?? "theorem",
            picks: Arr.makeBy(t.int(0, 2), () => t.int(0, 1 << 20)),
          }),
          prop: ({ kind, picks }) =>
            Effect.sync(() => {
              const size = nodes.length + AXIOMS.length;
              nodes.push({ kind, deps: Arr.map(picks, (p) => p % size) });
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        const dir = yield* Effect.acquireRelease(
          Effect.sync(() =>
            fs.realpathSync(
              fs.mkdtempSync(path.join(os.tmpdir(), "axiom-closure-"))
            )
          ),
          (d) =>
            Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
        );
        fs.writeFileSync(
          path.join(dir, "Sample.lean"),
          `${PRELUDE}${Arr.join(
            Arr.map(nodes, (n, i) => render(nodes, n, i)),
            "\n"
          )}\n`
        );
        const [full, partial] = yield* Effect.all(
          [audit(dir, AXIOMS), audit(dir, Arr.drop(AXIOMS, 1))],
          { concurrency: 2 }
        );
        const report = yield* Effect.fromResult(full);
        for (const [i, node] of nodes.entries()) {
          if (node.kind !== "theorem") continue;
          const id = i + AXIOMS.length;
          const claim = Arr.findFirst(
            report.receipt.claims,
            (c) => c.name === `n${String(id)}`
          );
          assert.isTrue(claim._tag === "Some", `n${String(id)}`);
          if (claim._tag !== "Some") continue;
          const listed = /axioms: ([^;]+)/u.exec(claim.value.evidence)?.[1];
          const expected = sorted(reach(nodes, id));
          assert.deepStrictEqual(
            listed === undefined ? [] : sorted(Str.split(",")(listed)),
            expected,
            `n${String(id)}`
          );
          assert.strictEqual(
            claim.value.status,
            expected.length === 0 ? "proven" : "assumed"
          );
        }
        assert.isTrue(Result.isFailure(partial));
        if (Result.isFailure(partial))
          assert.strictEqual(partial.failure.code, "unexpected-axiom");
      })
    ),
  60_000
);
