import { execFile } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { promisify } from "node:util";

import { assert } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { casesOf, it } from "../split-suite.fake.ts";
import {
  drawTapeRuns,
  replayTapeRuns,
  type Tape,
} from "../tape-replay.fake.ts";
import { driverSection } from "./driver-batch.fake.ts";
import * as LeanServices from "./lean-services.fake.ts";

const CLOSURE_CASES = ["reference", "audit"] as const;
const KEPT_CASES = casesOf(CLOSURE_CASES);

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

const audit = (
  dir: string,
  driverCache: V.LeanDriverCache,
  expectedAxioms: ReadonlyArray<string>
) =>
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
        driverCache,
        expectedAxioms,
      }).pipe(Layer.provide(LeanServices.layer))
    ),
    Effect.result
  );

const exec = promisify(execFile);
const elan = process.env.ELAN_HOME;
const LEAN = path.join(
  elan !== undefined && elan !== "" ? elan : path.join(os.homedir(), ".elan"),
  V.KERNEL_PIN.elanBinDir,
  "lean"
);

const HIDDEN = `axiom inValue : 0 = 0
axiom inType : 1 = 1
axiom unused : 2 = 2
def Marked {p : Prop} (_ : p) : Type := Nat
opaque hidden : { n : Nat // n = n } := ⟨0, inValue⟩
opaque typed : Marked inType := (0 : Nat)
inductive Loaded where
  | bare
  | loaded (tag : Marked inType)
mutual
inductive Left where
  | bare
  | next (r : Right)
inductive Right where
  | loaded (tag : Marked inValue)
  | back (l : Left)
end
def packed : { n : Nat // 4 = 4 } := ⟨0, (fun (_ : 0 = 0) (h : 4 = 4) => h) inValue rfl⟩
theorem viaSum : Loaded.bare = Loaded.bare := rfl
theorem viaMutual : Left.bare = Left.bare := rfl
theorem viaPacked : packed = packed := rfl
theorem viaTheorem : 0 = 0 := inValue
theorem viaHidden : hidden = hidden := rfl
theorem viaBoth : (hidden, typed) = (hidden, typed) := rfl
theorem viaNeither : 3 = 3 := rfl
`;
const PROBE = `import Driver
import Hidden
open Lean
local instance : MonadEnv (ReaderT Environment IO) := ⟨read, fun _ => pure ()⟩
run_meta do
  let env ← importModules #[{ module := \`Hidden, importAll := true }] {} (loadExts := false)
  let memo ← IO.mkRef ({} : AxiomMemo)
  let some idx := env.getModuleIdx? \`Hidden | throwError "missing module"
  for c in env.header.moduleData[idx.toNat]!.constNames do
    let some ci := env.find? c | throwError "missing constant"
    if ci.isUnsafe || ci.isPartial then continue
    let axs ← axiomsOf env memo c
    unless axs == (← (Lean.collectAxioms (m := ReaderT Environment IO) c).run env) do throwError "mismatch {c}"
    if [\`hidden, \`typed, \`viaHidden, \`viaBoth, \`viaSum, \`viaMutual, \`viaPacked, \`viaTheorem, \`viaNeither].contains c then
      IO.println s!"{c}: {axs.toList}"
`;

const followsReference = Effect.scoped(
  Effect.gen(function* () {
    const root = yield* Effect.acquireRelease(
      Effect.sync(() =>
        fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "axiom-opaque-")))
      ),
      (d) => Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
    );
    const lean = (args: ReadonlyArray<string>) =>
      Effect.tryPromise(() =>
        exec(LEAN, ["-j1", ...args], {
          cwd: root,
          env: { PATH: process.env.PATH, LEAN_PATH: root },
        })
      );
    fs.writeFileSync(
      path.join(root, "Driver.lean"),
      Arr.join(
        [
          "import Lean.Elab.Frontend",
          "open Lean",
          driverSection(["def die ", "def stdOk"]),
          driverSection(["structure AxiomMemo where", "def moduleConsts"]),
        ],
        "\n"
      )
    );
    fs.writeFileSync(path.join(root, "Hidden.lean"), HIDDEN);
    fs.writeFileSync(path.join(root, "Probe.lean"), PROBE);
    yield* LeanServices.buildFixture({
      lean: LEAN,
      cwd: root,
      steps: [
        ["-Dlinter.all=false", "-o", "Driver.olean", "Driver.lean"],
        ["-o", "Hidden.olean", "Hidden.lean"],
      ],
    });
    const probe = yield* Effect.result(lean(["Probe.lean"]));
    if (Result.isFailure(probe)) {
      const { cause } = probe.failure;
      if (
        cause instanceof Error &&
        "stdout" in cause &&
        typeof cause.stdout === "string"
      )
        assert.notMatch(
          cause.stdout,
          /Probe\.lean:\d+:\d+: error: (?:mismatch |cyclic dependency: Nat)/u,
          cause.stdout
        );
      return yield* probe.failure;
    }
    const { stdout } = probe.success;
    assert.sameMembers(Str.split("\n")(Str.trim(stdout)), [
      "hidden: [inValue]",
      "typed: [inType]",
      "viaHidden: [inValue]",
      "viaBoth: [inType, inValue]",
      "viaSum: [inType]",
      "viaMutual: [inValue]",
      "viaPacked: [inValue]",
      "viaTheorem: [inValue]",
      "viaNeither: []",
    ]);
  })
);

it.live(
  "follows opaque values like the reference collector, attributes exactly the reachable axioms, and refuses undeclared ones",
  () =>
    Effect.scoped(
      Effect.gen(function* () {
        if (!Arr.contains(KEPT_CASES, "audit")) {
          yield* followsReference;
        } else {
          const gen = (t: Tape) => ({
            kind: t.pick(KINDS) ?? "theorem",
            picks: Arr.makeBy(t.int(0, 2), () => t.int(0, 1 << 20)),
          });
          const drawn = drawTapeRuns({ seed: 0xa1_0c5, runs: 60, gen });
          const fixed: ReadonlyArray<Node> = [
            { kind: "sum", deps: [0] },
            { kind: "theorem", deps: [4] },
            { kind: "mutual", deps: [1] },
            { kind: "theorem", deps: [6] },
            { kind: "definition", deps: [2] },
            { kind: "theorem", deps: [8, 5] },
            { kind: "theorem", deps: [] },
          ];
          const nodeOf = (
            { kind, picks }: ReturnType<typeof gen>,
            run: number
          ): Node => {
            const size = fixed.length + run + AXIOMS.length;
            return { kind, deps: Arr.map(picks, (p) => p % size) };
          };
          const nodes = [
            ...fixed,
            ...Arr.map(drawn, ({ value }, run) => nodeOf(value, run)),
          ];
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
          const cache = yield* Effect.acquireRelease(
            Effect.sync(() => V.makeLeanDriverCache()),
            (c) => Effect.sync(() => c.dispose())
          );
          const [, full, partial] = yield* Effect.all(
            [
              followsReference,
              audit(dir, cache, AXIOMS),
              audit(dir, cache, Arr.drop(AXIOMS, 1)),
            ],
            { concurrency: 3 }
          );
          const report = yield* Effect.fromResult(full);
          const completedTheorems = new Set<number>();
          const completedNonTheorems = new Set<number>();
          const completedStatuses = new Set<string>();
          const expectedTheorems = Arr.flatMap(nodes, (node, i) =>
            node.kind === "theorem" ? [i] : []
          );
          const expectedNonTheorems = Arr.flatMap(nodes, (node, i) =>
            node.kind !== "theorem" ? [i] : []
          );
          const judge = (node: Node, i: number) => {
            assert.deepStrictEqual(nodes[i], node);
            if (node.kind !== "theorem") {
              completedNonTheorems.add(i);
              return;
            }
            const id = i + AXIOMS.length;
            const claim = Arr.findFirst(
              report.receipt.claims,
              (c) => c.name === `n${String(id)}`
            );
            assert(claim._tag === "Some", `n${String(id)}`);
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
            completedTheorems.add(i);
            completedStatuses.add(claim.value.status);
          };
          yield* replayTapeRuns({
            drawn,
            gen,
            prop: (value, run) =>
              Effect.sync(() => judge(nodeOf(value, run), fixed.length + run)),
          });
          for (const [i, node] of fixed.entries()) judge(node, i);
          assert.isNotEmpty(expectedTheorems);
          assert.isNotEmpty(expectedNonTheorems);
          assert.sameMembers([...completedTheorems], expectedTheorems);
          assert.sameMembers([...completedNonTheorems], expectedNonTheorems);
          assert.sameMembers([...completedStatuses], ["proven", "assumed"]);
          assert.isTrue(Result.isFailure(partial));
          if (Result.isFailure(partial))
            assert.strictEqual(partial.failure.code, "unexpected-axiom");
        }
      })
    ),
  60_000
);

const MUTUAL_SPLIT_SRC = `axiom X : Type
axiom Y : Type
axiom Z : Type
mutual
  inductive A : Type 1 where
    | mk
  inductive B : Type 1 where
    | mk : X → B
end
mutual
  inductive Even : Type 1 where
    | z : Z → Even
    | s : Odd → Even
  inductive Odd : Type 1 where
    | s : Y → Even → Odd
end
theorem t : A.mk = A.mk := rfl
theorem tb : B = B := rfl
theorem te : Even = Even := rfl
theorem to : Odd = Odd := rfl
`;

it.live(
  "preserves per-declaration axiom sets and closure hashes for mutual inductives in statement inspector",
  () =>
    Effect.scoped(
      Effect.gen(function* () {
        const root = yield* Effect.acquireRelease(
          Effect.sync(() =>
            fs.realpathSync(
              fs.mkdtempSync(path.join(os.tmpdir(), "axiom-mutual-"))
            )
          ),
          (d) =>
            Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
        );
        fs.writeFileSync(path.join(root, "Mutual.lean"), MUTUAL_SPLIT_SRC);
        fs.writeFileSync(
          path.join(root, "Insp.lean"),
          V.buildStatementInspectorSource([])
        );
        yield* LeanServices.buildFixture({
          lean: LEAN,
          cwd: root,
          steps: [["-o", "Mutual.olean", "Mutual.lean"]],
        });
        const { stdout } = yield* Effect.tryPromise(() =>
          exec(
            LEAN,
            ["-j1", "--run", "Insp.lean", "MUT", "Mutual", "1", "Mutual"],
            {
              cwd: root,
              env: {
                PATH: `${path.dirname(LEAN)}${path.delimiter}${process.env.PATH ?? ""}`,
                LEAN_PATH: root,
              },
            }
          )
        );
        const version =
          /version (\d+\.\d+\.\d+)/u.exec(
            Str.trim(
              (yield* Effect.tryPromise(() =>
                exec(LEAN, ["--version"], { cwd: root })
              )).stdout
            )
          )?.[1] ?? "4.36.0";
        const report = yield* Effect.fromResult(
          V.parseStatementInspectorOutput({
            output: stdout,
            nonce: "MUT",
            expectedVersion: version,
            toolchain: `leanprover/lean4:v${version}`,
            moduleName: "Mutual",
            specHash:
              "sha256:0000000000000000000000000000000000000000000000000000000000000000",
            closureModules: ["Mutual"],
            stdAllowedPrefixes: [],
            expectedAxioms: ["X", "Y", "Z"],
            sandbox: "none",
            memGuard: "none",
          })
        );
        const thmMap = new Map(
          Arr.map(report.theorems, (thm) => [thm.name, thm] as const)
        );
        const defMap = new Map(
          Arr.map(report.closure, (d) => [d.name, d] as const)
        );
        const entryOf = (
          block: "disjointLeft" | "disjointRight" | "cyclicEven" | "cyclicOdd",
          role: "induct" | "ctor" | "thm"
        ) => {
          const declName = {
            disjointLeft: { induct: "A", ctor: "A.mk", thm: "t" },
            disjointRight: { induct: "B", ctor: "B.mk", thm: "tb" },
            cyclicEven: { induct: "Even", ctor: "Even.z", thm: "te" },
            cyclicOdd: { induct: "Odd", ctor: "Odd.s", thm: "to" },
          }[block][role];
          let expectedAx: ReadonlyArray<string> = ["Y", "Z"];
          if (block === "disjointLeft") expectedAx = [];
          else if (block === "disjointRight") expectedAx = ["X"];
          const entry =
            role === "thm" ? thmMap.get(declName) : defMap.get(declName);
          return { declName, expectedAx, entry };
        };
        const verdict = yield* exhaustive({
          axes: {
            block: [
              "disjointLeft",
              "disjointRight",
              "cyclicEven",
              "cyclicOdd",
            ] as const,
            role: ["induct", "ctor", "thm"] as const,
          },
          prop: ({ block, role }) =>
            Effect.sync(() => {
              const { declName, expectedAx, entry } = entryOf(block, role);
              assert.isDefined(entry, declName);
              assert.deepStrictEqual(entry.axioms, expectedAx, declName);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.deepStrictEqual(defMap.get("Even.s")?.axioms, ["Y", "Z"]);
        const tThm = thmMap.get("t");
        assert.isDefined(tThm);
        const tDefs = Arr.map(tThm.closureNames, (n) => {
          const d = defMap.get(n);
          assert.isDefined(d);
          return d;
        });
        assert.strictEqual(
          tThm.transitiveClosureHash,
          V.computeTransitiveClosureHash({
            toolchain: `leanprover/lean4:v${version}`,
            name: "t",
            levelParams: tThm.levelParams,
            rawType: tThm.rawType,
            axioms: [],
            definitions: tDefs,
          })
        );
        assert.notStrictEqual(
          tThm.transitiveClosureHash,
          V.computeTransitiveClosureHash({
            toolchain: `leanprover/lean4:v${version}`,
            name: "t",
            levelParams: tThm.levelParams,
            rawType: tThm.rawType,
            axioms: ["X"],
            definitions: tDefs,
          })
        );
      })
    ),
  120_000
);
