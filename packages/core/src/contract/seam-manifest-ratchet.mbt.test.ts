import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { checkTapeRuns, type Tape } from "../tape-replay.fake.ts";

type Code = C.SeamRatchetViolationCode;
type Seam = C.SeamManifestEntry;
type Evidence = Omit<C.SeamEvidence, "manifestDigest" | "sourcesDigest">;
interface World {
  readonly seams: ReadonlyArray<Seam>;
  readonly base: ReadonlyArray<Seam>;
  readonly files: Readonly<Record<string, string>>;
  readonly evidence: Evidence;
  readonly replacements: ReadonlyArray<C.SeamReplacement>;
}

const nonEmpty = <T>(xs: ReadonlyArray<T>) => {
  if (!Arr.isReadonlyArrayNonEmpty(xs)) throw new TypeError("empty group");
  return xs;
};
const manifestOf = (seams: ReadonlyArray<Seam>): C.SeamManifest => ({
  schemaVersion: C.SEAM_MANIFEST_RATCHET_SCHEMA_VERSION,
  seams: nonEmpty(seams),
});

const makeSeam = (id: string, minVectors: number): Seam => ({
  id,
  guarantees: [
    { kind: "theorem", name: `${id}.capped` },
    { kind: "invariant", name: `${id}.solvent` },
  ],
  entrypoints: [
    {
      file: `src/${id}.ts`,
      symbol: "reserve",
      exercisedBy: [`src/${id}-app.ts`, `test/${id}.test.ts`],
    },
    {
      file: `rust/src/${id}.rs`,
      symbol: "reserve",
      exercisedBy: [`rust/src/${id}_app.rs`],
    },
  ],
  controls: [
    {
      _tag: "mutation",
      id: `${id}-uncapped`,
      targetFile: `src/${id}.ts`,
      find: "Math.min(n, 10)",
      replace: "n",
      testFile: `test/${id}.test.ts`,
      expectedFailure: "caps every reservation",
    },
    {
      _tag: "reported",
      id: `${id}-oracle`,
      testFile: `rust/tests/${id}.rs`,
    },
  ],
  parity: [
    {
      stream: `${id}-reserve`,
      minVectors,
      rustFile: `rust/tests/${id}.rs`,
      tsFile: `test/${id}.test.ts`,
    },
    {
      stream: `${id}-release`,
      minVectors: 1,
      rustFile: `rust/tests/${id}.rs`,
      tsFile: `test/${id}.test.ts`,
    },
  ],
  openObligations: [],
});
const filesOf = (id: string): Readonly<Record<string, string>> => ({
  [`src/${id}.ts`]: "export const reserve = (n: number) => Math.min(n, 10);\n",
  [`src/${id}-app.ts`]: `import { reserve } from "./${id}.ts";\nexport const run = () => reserve(3);\n`,
  [`test/${id}.test.ts`]: `import { reserve } from "../src/${id}.ts";\nit("caps every reservation", () => reserve(11));\nconst streams = ["${id}-reserve", "${id}-release"];\n`,
  [`rust/src/${id}.rs`]: "pub fn reserve(n: u64) -> u64 { n.min(10) }\n",
  [`rust/src/${id}_app.rs`]: `use crate::${id}::reserve;\npub fn run() -> u64 { reserve(3) }\n`,
  [`rust/tests/${id}.rs`]: `fn main() { println!("proofseam-parity ${id}-reserve {} vectors {} mismatches", 1, 0); let s = "${id}-release"; println!("proofseam-control ${id}-oracle killed"); }\n`,
});
const evidenceFor = (
  seams: ReadonlyArray<Seam>,
  vectors: number
): Evidence => ({
  guarantees: Arr.flatMap(seams, (s) =>
    Arr.map(s.guarantees, (g) => ({
      seam: s.id,
      ...g,
      outcome: "proved" as const,
    }))
  ),
  mutations: Arr.map(seams, (s) => ({
    seam: s.id,
    id: `${s.id}-uncapped`,
    outcome: "killed" as const,
  })),
  runs: Arr.map(seams, (s) => ({
    seam: s.id,
    exitCode: 0,
    output: `running 1 test\ntest parity ... proofseam-parity ${s.id}-reserve ${String(vectors)} vectors 0 mismatches\nproofseam-control ${s.id}-oracle killed\ntest result: ok\n`,
  })),
  paired: Arr.map(seams, (s) => ({
    seam: s.id,
    stream: `${s.id}-release`,
    cases: [
      { caseId: "zero", rust: { out: 0 }, ts: { out: 0 } },
      { caseId: "one", rust: { out: 1, ok: true }, ts: { ok: true, out: 1 } },
    ],
  })),
});
const genWorld = (t: Tape): World => {
  const floor = t.int(1, 900);
  const seams = Arr.makeBy(t.int(2, 3), (i) =>
    makeSeam(`pool${String(i)}`, floor)
  );
  return {
    seams,
    base: seams,
    files: Rec.fromEntries(
      Arr.flatMap(seams, (s) => Rec.toEntries(filesOf(s.id)))
    ),
    evidence: evidenceFor(seams, floor + t.int(0, 50)),
    replacements: [],
  };
};
const sourcesOf = (w: World): ReadonlyArray<C.SeamSource> =>
  Arr.map(C.seamSourcePaths(manifestOf(w.seams)), (path) => ({
    path,
    content: w.files[path] ?? null,
  }));
const requestOf = (w: World): C.SeamRatchetRequest => ({
  schemaVersion: C.SEAM_MANIFEST_RATCHET_SCHEMA_VERSION,
  manifest: manifestOf(w.seams),
  anchor: { _tag: "baseManifest", manifest: manifestOf(w.base) },
  evidence: {
    ...w.evidence,
    manifestDigest: C.computeSeamManifestDigest(manifestOf(w.seams)),
    sourcesDigest: C.computeSeamSourcesDigest(sourcesOf(w)),
  },
  replacements: w.replacements,
});
const judge = (
  request: C.SeamRatchetRequest,
  sources: ReadonlyArray<C.SeamSource>
) => {
  const v = C.evaluateSeamRatchet({ request, sources });
  assert.isTrue(S.is(C.SeamRatchetVerdict)(v));
  assert.strictEqual(v.accepted, v.violations.length === 0);
  return v;
};
const codesOf = (v: C.SeamRatchetVerdict) =>
  Arr.sort(Arr.dedupe(Arr.map(v.violations, (x) => x.code)), Order.String);

const editSeam = (w: World, id: string, edit: (s: Seam) => Seam): World => ({
  ...w,
  seams: Arr.map(w.seams, (s) => (s.id === id ? edit(s) : s)),
});
const editFile = (
  w: World,
  path: string,
  edit: (text: string) => string
): World => ({
  ...w,
  files: { ...w.files, [path]: edit(w.files[path] ?? "") },
});
const editEvidence = (w: World, edit: Partial<Evidence>): World => ({
  ...w,
  evidence: { ...w.evidence, ...edit },
});
const editMutation = (
  w: World,
  id: string,
  edit: Partial<Extract<C.SeamControl, { readonly _tag: "mutation" }>>
): World => {
  const change = (s: Seam): Seam => ({
    ...s,
    controls: Arr.map(s.controls, (c) =>
      c._tag === "mutation" ? { ...c, ...edit } : c
    ),
  });
  const next = editSeam(w, id, change);
  return { ...next, base: next.seams };
};
const editRun = (w: World, id: string, edit: (out: string) => string): World =>
  editEvidence(w, {
    runs: Arr.map(w.evidence.runs, (r) =>
      r.seam === id ? { ...r, output: edit(r.output) } : r
    ),
  });
const swap = (from: string, to: string) => Str.replaceAll(from, to);
const renamed = (w: World, id: string): World =>
  editEvidence(
    editSeam(w, id, (s) => ({
      ...s,
      guarantees: [
        { kind: "theorem", name: `${id}.bounded` },
        { kind: "invariant", name: `${id}.solvent` },
      ],
    })),
    {
      guarantees: Arr.map(w.evidence.guarantees, (g) =>
        g.name === `${id}.capped` ? { ...g, name: `${id}.bounded` } : g
      ),
    }
  );
const replacing = (id: string): C.SeamReplacement => ({
  seam: id,
  item: "guarantee",
  from: `theorem:${id}.capped`,
  to: `theorem:${id}.bounded`,
  reason: "renamed",
});

const pinTo = (
  w: World,
  id: string,
  pins: Pick<C.SeamGuarantee, "statementHash" | "invariantDigest">
): World =>
  editEvidence(
    editSeam(w, id, (s) => ({
      ...s,
      guarantees: nonEmpty(
        Arr.map(s.guarantees, (g) =>
          g.name === `${id}.capped` ? { ...g, ...pins } : g
        )
      ),
    })),
    {
      guarantees: Arr.map(w.evidence.guarantees, (g) =>
        g.name === `${id}.capped` ? { ...g, ...pins } : g
      ),
    }
  );
const H1 = C.sha256Digest("n <= 10");
const H2 = C.sha256Digest("n <= 11");
type Fault = (w: World, id: string) => World;
type Pins = Pick<C.SeamGuarantee, "statementHash" | "invariantDigest">;
const suffix = (pins: Pins) =>
  `${pins.statementHash === undefined ? "" : `#statement=${pins.statementHash}`}${pins.invariantDigest === undefined ? "" : `#invariant=${pins.invariantDigest}`}`;
const stripped = (w: World, id: string, from: Pins, to: Pins): World => ({
  ...pinTo(w, id, to),
  base: pinTo(w, id, from).seams,
  replacements: [
    {
      ...replacing(id),
      from: `theorem:${id}.capped${suffix(from)}`,
      to: `theorem:${id}.capped${suffix(to)}`,
    },
  ],
});
const FAULTS = {
  intact: [(w) => w, []],
  raisedFloor: [
    (w, id) => ({
      ...w,
      base: Arr.map(w.base, (s) =>
        s.id === id
          ? {
              ...s,
              parity: Arr.map(s.parity, (p) => ({ ...p, minVectors: 1 })),
            }
          : s
      ),
    }),
    [],
  ],
  newSeam: [
    (w, id) => ({ ...w, base: Arr.filter(w.base, (s) => s.id !== id) }),
    [],
  ],
  droppedSeam: [
    (w, id) => {
      const seams = Arr.filter(w.seams, (s) => s.id !== id);
      return { ...w, seams, evidence: evidenceFor(seams, 1_000) };
    },
    ["seam-dropped"],
  ],
  droppedGuarantee: [
    (w, id) =>
      editEvidence(
        editSeam(w, id, (s) => ({
          ...s,
          guarantees: nonEmpty(s.guarantees.slice(1)),
        })),
        {
          guarantees: Arr.filter(
            w.evidence.guarantees,
            (g) => g.name !== `${id}.capped`
          ),
        }
      ),
    ["item-dropped"],
  ],
  renamedGuarantee: [renamed, ["item-dropped"]],
  replacedGuarantee: [
    (w, id) => ({ ...renamed(w, id), replacements: [replacing(id)] }),
    [],
  ],
  replacementReused: [
    (w, id) => {
      const next = renamed(w, id);
      const extra = { kind: "property" as const, name: `${id}.live` };
      return {
        ...next,
        base: Arr.map(w.base, (s) =>
          s.id === id ? { ...s, guarantees: [...s.guarantees, extra] } : s
        ),
        replacements: [
          replacing(id),
          { ...replacing(id), from: `property:${id}.live` },
        ],
      };
    },
    ["item-dropped", "stale-replacement"],
  ],
  replacementToExisting: [
    (w, id) => ({
      ...renamed(w, id),
      replacements: [{ ...replacing(id), to: `invariant:${id}.solvent` }],
    }),
    ["item-dropped", "stale-replacement"],
  ],
  replacementToMissing: [
    (w, id) => ({
      ...renamed(w, id),
      replacements: [{ ...replacing(id), to: `theorem:${id}.absent` }],
    }),
    ["item-dropped", "stale-replacement"],
  ],
  replacementOfOtherItem: [
    (w, id) => ({
      ...renamed(w, id),
      replacements: [{ ...replacing(id), item: "control" }],
    }),
    ["item-dropped", "stale-replacement"],
  ],
  idleReplacement: [
    (w, id) => ({ ...w, replacements: [replacing(id)] }),
    ["stale-replacement"],
  ],
  addedPins: [
    (w, id) => pinTo(w, id, { statementHash: H1, invariantDigest: H2 }),
    [],
  ],
  addedSecondPin: [
    (w, id) => ({
      ...pinTo(w, id, { statementHash: H1, invariantDigest: H2 }),
      base: pinTo(w, id, { invariantDigest: H2 }).seams,
    }),
    [],
  ],
  weakenedStatement: [
    (w, id) => ({
      ...pinTo(w, id, { statementHash: H2 }),
      base: pinTo(w, id, { statementHash: H1 }).seams,
    }),
    ["item-dropped"],
  ],
  weakenedInvariant: [
    (w, id) => ({
      ...pinTo(w, id, { statementHash: H1, invariantDigest: H2 }),
      base: pinTo(w, id, { statementHash: H1, invariantDigest: H1 }).seams,
    }),
    ["item-dropped"],
  ],
  droppedPin: [
    (w, id) => ({ ...w, base: pinTo(w, id, { statementHash: H1 }).seams }),
    ["item-dropped"],
  ],
  otherStatementProved: [
    (w, id) => ({
      ...pinTo(w, id, { statementHash: H1 }),
      evidence: pinTo(w, id, { statementHash: H2 }).evidence,
    }),
    ["guarantee-unproved"],
  ],
  unpinnedProof: [
    (w, id) => ({
      ...pinTo(w, id, { invariantDigest: H1 }),
      evidence: w.evidence,
    }),
    ["guarantee-unproved"],
  ],
  pinReusedAsReplacement: [
    (w, id) => ({
      ...pinTo(w, id, { statementHash: H1 }),
      base: Arr.map(w.base, (s) =>
        s.id === id
          ? {
              ...s,
              guarantees: [
                ...s.guarantees,
                { kind: "property" as const, name: `${id}.live` },
              ],
            }
          : s
      ),
      replacements: [
        {
          ...replacing(id),
          from: `property:${id}.live`,
          to: `theorem:${id}.capped#statement=${H1}`,
        },
      ],
    }),
    ["item-dropped", "stale-replacement"],
  ],
  strippedStatement: [
    (w, id) => stripped(w, id, { statementHash: H1 }, {}),
    ["item-dropped", "stale-replacement"],
  ],
  strippedInvariant: [
    (w, id) => stripped(w, id, { invariantDigest: H1 }, {}),
    ["item-dropped", "stale-replacement"],
  ],
  swappedPinKind: [
    (w, id) => stripped(w, id, { statementHash: H1 }, { invariantDigest: H1 }),
    ["item-dropped", "stale-replacement"],
  ],
  halfStrippedPins: [
    (w, id) =>
      stripped(
        w,
        id,
        { statementHash: H1, invariantDigest: H1 },
        { statementHash: H2 }
      ),
    ["item-dropped", "stale-replacement"],
  ],
  renamedWithoutPin: [
    (w, id) => ({
      ...renamed(w, id),
      base: pinTo(w, id, { statementHash: H1 }).seams,
      replacements: [
        { ...replacing(id), from: `theorem:${id}.capped#statement=${H1}` },
      ],
    }),
    ["item-dropped", "stale-replacement"],
  ],
  repinnedStatement: [
    (w, id) => stripped(w, id, { statementHash: H1 }, { statementHash: H2 }),
    [],
  ],
  foreignRun: [
    (w) =>
      editEvidence(w, {
        runs: [...w.evidence.runs, { seam: "ghost", exitCode: 0, output: "" }],
      }),
    ["undeclared-evidence"],
  ],
  foreignFailedRun: [
    (w) =>
      editEvidence(w, {
        runs: [{ seam: "ghost", exitCode: 1, output: "" }, ...w.evidence.runs],
      }),
    ["undeclared-evidence"],
  ],
  unreadableMutation: [
    (w, id) => editMutation(w, id, { replace: "`" }),
    ["unwired-control"],
  ],
  inertFailure: [
    (w, id) =>
      editFile(
        w,
        `test/${id}.test.ts`,
        (s) =>
          `${swap("caps every reservation", "works")(s)}const label = "caps every reservation";\n`
      ),
    ["unwired-control"],
  ],
  parenthesizedFailure: [
    (w, id) =>
      editFile(
        w,
        `test/${id}.test.ts`,
        (s) =>
          `${swap("caps every reservation", "works")(s)}if ("caps every reservation") run();\n`
      ),
    ["unwired-control"],
  ],
  indexedFailure: [
    (w, id) =>
      editFile(
        w,
        `test/${id}.test.ts`,
        (s) =>
          `${swap("caps every reservation", "works")(s)}names["caps every reservation"];\n`
      ),
    ["unwired-control"],
  ],
  failureInFirstCall: [
    (w, id) =>
      editFile(
        w,
        `test/${id}.test.ts`,
        (s) =>
          `run\n("caps every reservation");\n${swap("caps every reservation", "works")(s)}`
      ),
    [],
  ],
  failureAsMessage: [
    (w, id) =>
      editFile(
        w,
        `test/${id}.test.ts`,
        (s) =>
          `${swap("caps every reservation", "works")(s)}assert.isTrue(ok([1, 2]), "caps every reservation");\n`
      ),
    [],
  ],
  inertMarker: [
    (w, id) =>
      editFile(
        w,
        `rust/tests/${id}.rs`,
        swap(
          `println!("proofseam-control ${id}-oracle killed")`,
          `let _s = "proofseam-control ${id}-oracle killed"`
        )
      ),
    ["unwired-control"],
  ],
  commentedMarker: [
    (w, id) =>
      editFile(
        w,
        `rust/tests/${id}.rs`,
        swap(
          `println!("proofseam-control ${id}-oracle killed")`,
          `println!(/* proofseam-control ${id}-oracle killed */ "done")`
        )
      ),
    ["unwired-control"],
  ],
  markerAfterDeclaration: [
    (w, id) => {
      const next = editSeam(w, id, (s) => ({
        ...s,
        controls: nonEmpty(
          Arr.map(s.controls, (c) =>
            c._tag === "reported" ? { ...c, testFile: `test/${id}.test.ts` } : c
          )
        ),
      }));
      return {
        ...editFile(
          next,
          `test/${id}.test.ts`,
          (s) =>
            `${s}let log: typeof console.log\n("proofseam-control ${id}-oracle killed");\n`
        ),
        base: next.seams,
      };
    },
    ["unwired-control"],
  ],
  formattedMarker: [
    (w, id) =>
      editFile(
        w,
        `rust/tests/${id}.rs`,
        swap(
          `println!("proofseam-control ${id}-oracle killed")`,
          `format!("proofseam-control ${id}-oracle killed")`
        )
      ),
    ["unwired-control"],
  ],
  wideTextBeforeMarker: [
    (w, id) =>
      editFile(
        w,
        `rust/tests/${id}.rs`,
        (s) => `fn z() { let _s = "${Str.repeat(200)("\u{1f512}")}"; }\n${s}`
      ),
    [],
  ],
  droppedExerciser: [
    (w, id) =>
      editSeam(w, id, (s) => ({
        ...s,
        entrypoints: nonEmpty(
          Arr.map(s.entrypoints, (e) => ({
            ...e,
            exercisedBy: nonEmpty(e.exercisedBy.slice(0, 1)),
          }))
        ),
      })),
    ["item-dropped"],
  ],
  droppedEntrypoint: [
    (w, id) =>
      editSeam(w, id, (s) => ({
        ...s,
        entrypoints: nonEmpty(s.entrypoints.slice(0, 1)),
      })),
    ["item-dropped"],
  ],
  softenedControl: [
    (w, id) => ({
      ...editMutation(w, id, { replace: "0" }),
      base: w.base,
    }),
    ["item-dropped"],
  ],
  droppedControl: [
    (w, id) =>
      editEvidence(
        editSeam(w, id, (s) => ({
          ...s,
          controls: nonEmpty(s.controls.slice(1)),
        })),
        {
          mutations: Arr.filter(w.evidence.mutations, (m) => m.seam !== id),
        }
      ),
    ["item-dropped"],
  ],
  loweredFloor: [
    (w, id) => ({
      ...w,
      base: Arr.map(w.base, (s) =>
        s.id === id
          ? {
              ...s,
              parity: Arr.map(s.parity, (p) => ({
                ...p,
                minVectors: p.minVectors + 1,
              })),
            }
          : s
      ),
    }),
    ["parity-floor-weakened"],
  ],
  parityTradedForObligation: [
    (w, id) =>
      editEvidence(
        editRun(
          editSeam(w, id, (s) => ({
            ...s,
            parity: [],
            openObligations: [{ id: "later", reason: "todo" }],
          })),
          id,
          swap("proofseam-parity", "parity")
        ),
        { paired: Arr.filter(w.evidence.paired, (p) => p.seam !== id) }
      ),
    ["parity-floor-weakened"],
  ],
  missingParity: [
    (w, id) => {
      const next = editEvidence(
        editRun(
          editSeam(w, id, (s) => ({ ...s, parity: [] })),
          id,
          swap("proofseam-parity", "parity")
        ),
        { paired: Arr.filter(w.evidence.paired, (p) => p.seam !== id) }
      );
      return { ...next, base: next.seams };
    },
    ["missing-parity"],
  ],
  missingSource: [
    (w, id) => ({ ...w, files: Rec.remove(w.files, `src/${id}-app.ts`) }),
    ["unresolved-source"],
  ],
  unexported: [
    (w, id) => editFile(w, `src/${id}.ts`, swap("export const", "const")),
    ["unwired-entrypoint"],
  ],
  privateRust: [
    (w, id) => editFile(w, `rust/src/${id}.rs`, swap("pub fn", "fn")),
    ["unwired-entrypoint"],
  ],
  testOnlyCaller: [
    (w, id) => {
      const next = editSeam(w, id, (seam) => ({
        ...seam,
        entrypoints: nonEmpty(
          Arr.map(seam.entrypoints, (e) =>
            Str.endsWith(".rs")(e.file)
              ? e
              : { ...e, exercisedBy: nonEmpty([`test/${id}.test.ts`]) }
          )
        ),
      }));
      return { ...next, base: next.seams };
    },
    ["unwired-entrypoint"],
  ],
  unusedEntrypoint: [
    (w, id) => editFile(w, `src/${id}-app.ts`, swap("reserve(3)", "3")),
    ["unwired-entrypoint"],
  ],
  testOnlyEntrypoint: [
    (w, id) => {
      const next = editSeam(w, id, (s) => ({
        ...s,
        entrypoints: nonEmpty(
          Arr.map(s.entrypoints, (e) =>
            Str.endsWith(".rs")(e.file)
              ? e
              : { ...e, file: `test/${id}/pool.ts` }
          )
        ),
      }));
      return {
        ...editFile(
          next,
          `test/${id}/pool.ts`,
          () => w.files[`src/${id}.ts`] ?? ""
        ),
        base: next.seams,
      };
    },
    ["unwired-entrypoint"],
  ],
  findMissing: [
    (w, id) => editMutation(w, id, { find: "Math.max(n, 10)" }),
    ["unwired-control"],
  ],
  findRepeated: [
    (w, id) =>
      editFile(
        w,
        `src/${id}.ts`,
        (s) => `${s}const again = (n: number) => Math.min(n, 10);\n`
      ),
    ["unwired-control"],
  ],
  commentOnlyMutation: [
    (w, id) =>
      editFile(
        editMutation(w, id, { find: "at most ten", replace: "anything" }),
        `src/${id}.ts`,
        (s) => `${s}// at most ten\n`
      ),
    ["unwired-control"],
  ],
  noOpMutation: [
    (w, id) => editMutation(w, id, { replace: "Math.min(n, 10)" }),
    ["unwired-control"],
  ],
  mutatesTest: [
    (w, id) =>
      editMutation(w, id, {
        targetFile: `test/${id}.test.ts`,
        find: "reserve(11)",
      }),
    ["unwired-control"],
  ],
  untestedMutation: [
    (w, id) =>
      editFile(
        editMutation(w, id, { testFile: `src/${id}-app.ts` }),
        `src/${id}-app.ts`,
        (text) => `${text}run("caps every reservation");\n`
      ),
    ["unwired-control"],
  ],
  commentedFailure: [
    (w, id) =>
      editFile(
        w,
        `test/${id}.test.ts`,
        (s) =>
          `${swap("caps every reservation", "works")(s)}// caps every reservation\n`
      ),
    ["unwired-control"],
  ],
  silentControl: [
    (w, id) =>
      editFile(
        w,
        `rust/tests/${id}.rs`,
        (s) =>
          `${swap(`proofseam-control ${id}-oracle killed`, "done")(s)}// proofseam-control ${id}-oracle killed\n`
      ),
    ["unwired-control"],
  ],
  unregisteredControl: [
    (w, id) =>
      editFile(
        w,
        `rust/tests/${id}.rs`,
        (s) => `${s}fn x() { println!("proofseam-control ghost killed"); }\n`
      ),
    ["unregistered-control"],
  ],
  duplicateControl: [
    (w, id) => {
      const next = editSeam(w, id, (s) => ({
        ...s,
        controls: [
          ...s.controls,
          ...Arr.flatMap(s.controls, (c) =>
            c._tag === "mutation" ? [{ ...c, id: `${id}-twin` }] : []
          ),
        ],
      }));
      return editEvidence(next, {
        mutations: [
          ...w.evidence.mutations,
          { seam: id, id: `${id}-twin`, outcome: "killed" },
        ],
      });
    },
    ["duplicate-control"],
  ],
  unnamedStream: [
    (w, id) =>
      editFile(
        w,
        `test/${id}.test.ts`,
        swap(`"${id}-release"`, `"${id}-release-2"`)
      ),
    ["unwired-parity"],
  ],
  unprovedGuarantee: [
    (w, id) =>
      editEvidence(w, {
        guarantees: Arr.map(w.evidence.guarantees, (g) =>
          g.name === `${id}.capped`
            ? { ...g, outcome: "inconclusive" as const }
            : g
        ),
      }),
    ["guarantee-unproved"],
  ],
  missingGuarantee: [
    (w, id) =>
      editEvidence(w, {
        guarantees: Arr.filter(w.evidence.guarantees, (g) => g.seam !== id),
      }),
    ["guarantee-unproved"],
  ],
  repeatedGuarantee: [
    (w, id) =>
      editEvidence(w, {
        guarantees: [
          {
            seam: id,
            kind: "theorem",
            name: `${id}.capped`,
            outcome: "refuted",
          },
          ...w.evidence.guarantees,
        ],
      }),
    ["duplicate-evidence"],
  ],
  foreignGuarantee: [
    (w, id) =>
      editEvidence(w, {
        guarantees: [
          ...w.evidence.guarantees,
          { seam: id, kind: "theorem", name: "Ghost", outcome: "proved" },
        ],
      }),
    ["undeclared-evidence"],
  ],
  survivedControl: [
    (w, id) =>
      editEvidence(w, {
        mutations: Arr.map(w.evidence.mutations, (m) =>
          m.seam === id ? { ...m, outcome: "survived" as const } : m
        ),
      }),
    ["control-not-killed"],
  ],
  repeatedMutation: [
    (w, id) =>
      editEvidence(w, {
        mutations: [
          ...w.evidence.mutations,
          { seam: id, id: `${id}-uncapped`, outcome: "survived" },
        ],
      }),
    ["duplicate-evidence"],
  ],
  mutationClaimedByLog: [
    (w, id) =>
      editRun(
        editEvidence(w, {
          mutations: Arr.filter(w.evidence.mutations, (m) => m.seam !== id),
        }),
        id,
        (out) => `${out}proofseam-control ${id}-uncapped killed\n`
      ),
    ["control-not-killed", "undeclared-evidence"],
  ],
  failedRun: [
    (w, id) =>
      editEvidence(w, {
        runs: Arr.map(w.evidence.runs, (r) =>
          r.seam === id ? { ...r, exitCode: 101 } : r
        ),
      }),
    ["control-not-killed", "failed-run", "parity-not-reported"],
  ],
  malformedLine: [
    (w, id) =>
      editRun(
        w,
        id,
        (out) => `${out}proofseam-parity ${id}-reserve many vectors\n`
      ),
    ["malformed-report"],
  ],
  contradictedOnOneLine: [
    (w, id) =>
      editRun(
        w,
        id,
        swap(
          `proofseam-parity ${id}-reserve`,
          `proofseam-parity ${id}-reserve 9999 vectors 1 mismatches proofseam-parity ${id}-reserve`
        )
      ),
    ["malformed-report", "parity-not-reported"],
  ],
  undeclaredOnOneLine: [
    (w, id) =>
      editRun(
        w,
        id,
        swap(
          `proofseam-parity ${id}-reserve`,
          `proofseam-parity ghost 5 vectors 0 mismatches proofseam-parity ${id}-reserve`
        )
      ),
    ["malformed-report", "parity-not-reported"],
  ],
  controlBehindReport: [
    (w, id) =>
      editRun(
        w,
        id,
        swap(
          `proofseam-control ${id}-oracle`,
          `proofseam-control ghost survived\rproofseam-control ${id}-oracle`
        )
      ),
    ["control-not-killed", "malformed-report"],
  ],
  mixedReportsOnOneLine: [
    (w, id) =>
      editRun(
        w,
        id,
        swap(
          "0 mismatches\nproofseam-control",
          "0 mismatches proofseam-control"
        )
      ),
    ["control-not-killed", "malformed-report", "parity-not-reported"],
  ],
  gluedReport: [
    (w, id) => editRun(w, id, (out) => `${out}proofseam-parityx\n`),
    ["malformed-report"],
  ],
  splitStreamName: [
    (w, id) =>
      editFile(
        w,
        `test/${id}.test.ts`,
        swap(`"${id}-release"`, `"${id}-release\u00e9"`)
      ),
    ["unwired-parity"],
  ],
  splitOutputCall: [
    (w, id) =>
      editFile(w, `rust/tests/${id}.rs`, swap("println!", "\u00e9println!")),
    ["unwired-control"],
  ],
  repeatedStream: [
    (w, id) =>
      editRun(
        w,
        id,
        (out) =>
          `proofseam-parity ${id}-reserve 9999 vectors 3 mismatches\n${out}`
      ),
    ["duplicate-evidence", "parity-mismatch"],
  ],
  foreignStream: [
    (w, id) =>
      editRun(
        w,
        id,
        (out) => `${out}proofseam-parity ghost 5 vectors 0 mismatches\n`
      ),
    ["undeclared-evidence"],
  ],
  reportedMismatch: [
    (w, id) => editRun(w, id, swap("0 mismatches", "2 mismatches")),
    ["parity-mismatch"],
  ],
  fewVectors: [
    (w, id) => ({
      ...editSeam(w, id, (s) => ({
        ...s,
        parity: Arr.map(s.parity, (p) => ({ ...p, minVectors: 1_000 })),
      })),
    }),
    ["parity-below-floor"],
  ],
  pairedMismatch: [
    (w, id) =>
      editEvidence(w, {
        paired: Arr.map(w.evidence.paired, (p) =>
          p.seam === id
            ? {
                ...p,
                cases: [...p.cases, { caseId: "bad", rust: 1, ts: "1" }],
              }
            : p
        ),
      }),
    ["parity-mismatch"],
  ],
  oneSidedCase: [
    (w, id) =>
      editEvidence(w, {
        paired: Arr.map(w.evidence.paired, (p) =>
          p.seam === id
            ? { ...p, cases: [...p.cases, { caseId: "gone", rust: 1 }] }
            : p
        ),
      }),
    ["parity-mismatch"],
  ],
  emptyCase: [
    (w, id) =>
      editEvidence(w, {
        paired: Arr.map(w.evidence.paired, (p) =>
          p.seam === id
            ? { ...p, cases: [...p.cases, { caseId: "neither" }] }
            : p
        ),
      }),
    ["parity-mismatch"],
  ],
  repeatedCase: [
    (w, id) =>
      editEvidence(w, {
        paired: Arr.map(w.evidence.paired, (p) =>
          p.seam === id
            ? { ...p, cases: Arr.flatMap(p.cases, (c) => [c, c]) }
            : p
        ),
      }),
    ["duplicate-evidence"],
  ],
} satisfies Readonly<Record<string, readonly [Fault, ReadonlyArray<Code>]>>;
const NAMES = Rec.keys(FAULTS);

const STRING = '"/ reserve(1) //"';
const HIDDEN = 'const s = " reserve(1) //";';
const USES: ReadonlyArray<readonly [string, string, ReadonlyArray<Code>]> = [
  ["ts", "const f = () => reserve(1);", []],
  ["ts", "const f = `total ${reserve(1)}`;", []],
  ["ts", "const f = `a ${`b ${reserve(1)}`} c`;", []],
  ["ts", "const q = /[\"'`]/u; const f = reserve;", []],
  ["ts", "const h = 4 / 2; const f = reserve; const g = 1 / 2;", []],
  ["ts", "const o = { a: { b: 1 } }; const s = `${o.a.b}`; reserve(1);", []],
  ["ts", "// reserve(1)", ["unwired-entrypoint"]],
  ["ts", "/* reserve(1) */", ["unwired-entrypoint"]],
  ["ts", 'const s = "reserve(1)";', ["unwired-entrypoint"]],
  ["ts", "const s = 'it\\'s reserve(1)';", ["unwired-entrypoint"]],
  ["ts", "const s = `reserve(1)`;", ["unwired-entrypoint"]],
  ["ts", "const s = `${1} reserve(1)`;", ["unwired-entrypoint"]],
  ["ts", "const r = /reserve/u;", ["unwired-entrypoint"]],
  ["ts", 'import { reserve } from "./pool.ts";', ["unwired-entrypoint"]],
  ["ts", 'export { reserve } from "./pool.ts";', ["unwired-entrypoint"]],
  [
    "ts",
    'import type { reserve } from "./pool.ts"\nconst f = () => 1\n',
    ["unwired-entrypoint"],
  ],
  ["ts", 'import p, {\n  reserve,\n} from "./p.ts"\nreserve(1)\n', []],
  ["ts", 'const p = await import("./pool.ts"); p.reserve(1);', []],
  ...Arr.map(
    [
      'import\n  { reserve } from "./pool.ts";',
      'import {\n  reserve,\n}\nfrom\n"./pool.ts";',
      'import type\n  { reserve }\n  from "./pool.ts";',
      'import type\n  reserve\n  from "./pool.ts";',
      'import\n  reserve\n  from "./pool.ts";',
      'import\n  pool,\n  { reserve } from "./pool.ts";',
      'import\n  * as reserve\n  from "./pool.ts";',
      'import pool,\n  * as reserve from "./pool.ts";',
      'import defer * as reserve from "./pool.ts";',
      'import /* a */\n  // b\n  { reserve } from "./pool.ts";',
      'import { caf\\u{e9}, reserve } from "./pool.ts";',
      'import { caf\u00e9 as other,\n reserve } from "./pool.ts";',
      'import pool from "./pool.ts" with { reserve: "x" };',
      'import "./pool.ts" with { reserve: "x" };',
      'import reserve =\n  require("./pool.ts");',
      "import other =\n  pool\n  .reserve;",
      'export\n  { reserve }\n  from "./pool.ts";',
      'export type\n  { reserve } from "./pool.ts";',
      'export\n  *\n  as reserve\n  from "./pool.ts";',
      'export * as "x" from "./pool.ts" with { reserve: "x" };',
      'import { reserve } from "./pool.ts";\nexport default reserve;',
      'import { reserve } from "./pool.ts";\nexport default\n  reserve\n',
      'import { reserve } from "./pool.ts";\nexport = reserve;',
      "export as namespace reserve;",
      "const reserve\u00e9 = 1;",
      "const \u00e9reserve = 1;",
      "const reserve\\u0061 = 1;",
      "const \\u{61}reserve = 1;",
      'const \u00e9of = 4; const f = \u00e9of / "/ reserve(1) ";',
      'const $in = 4; const f = $in / "/ reserve(1) ";',
      'const f = o.in / "/ reserve(1) ";',
      `const xa = 4;\nconst f = x\\u{61} / ${STRING}.length;`,
      `const f = \\u{69}n / ${STRING};`,
      `const f = "a" / ${STRING};`,
      `const f = \`a\` / ${STRING};`,
      `const f = \`a\${1}\` / ${STRING};`,
      `const f = \`\${g()}\${/"/u.source}\`; ${HIDDEN}`,
      `const f = /a/u / ${STRING};`,
      `const f = 4 /* ${Str.repeat(50)("c")} */ / ${STRING};`,
      `const f = 4${Str.repeat(50)(" ")}/ ${STRING};`,
      `const f = x! / ${STRING};`,
      `const f = g()! / ${STRING};`,
      `const f = i++ / ${STRING};`,
      `const f = i-- / ${STRING};`,
      `const f = 4 / /"/u.x; ${HIDDEN}`,
      `if (x) /"/u.test(y); ${HIDDEN}`,
      `for (const a of g(1)) /"/u.test(a); ${HIDDEN}`,
      `const f = o.if(x) / ${STRING};`,
      `throw /"/u.x; ${HIDDEN}`,
      `const f = !/"/u.test(y); ${HIDDEN}`,
      `const f = () => /"/u; ${HIDDEN}`,
      `const f = () => { return!/"/u.test(y); }; ${HIDDEN}`,
      "const f = 1 < /reserve(1)/.source.length;",
      "const f = 1 << /reserve(1)/.source.length;",
      "const f = 1 >= /reserve(1)/.source.length;",
      `declare const x: number; const f = x ! / ${STRING}.length;`,
      `const f = x /* c */ ! / ${STRING};`,
      `const f = x ! /* c */ ! / ${STRING};`,
      `const f = g() ! / ${STRING};`,
      `const f = x ++ / ${STRING};`,
      `const f = x /* c */ -- / ${STRING};`,
      `const f = (x\n  / ${STRING}.length);`,
      `x\n!/"/u.test(y); ${HIDDEN}`,
      `x /*\n*/ !/"/u.test(y); ${HIDDEN}`,
      `if (x) !/"/u.test(y); ${HIDDEN}`,
      `for await (const a of g()) /"/u.test(a); ${HIDDEN}`,
      `const f = [.../"/u.source]; ${HIDDEN}`,
      `const f = a+++/"/u.y; ${HIDDEN}`,
      `const f = 4. / ${STRING};`,
      `const f = 0x1e / ${STRING};`,
      `const f = c\\u0062se / ${STRING};`,
      `const f = \\u0069n / ${STRING};`,
      `class A { #in = 4; f() { return this.#in / ${STRING}; } }`,
      `class A { #if(x) {} f() { return this.#if(1) / ${STRING}; } }`,
      `const f = o?.in / ${STRING};`,
      "\ufeff#! reserve(1)\nconst a = 1;",
      "// a\r`\n reserve(1) \n// a\r`",
      "// a\u2028`\n reserve(1) \n// a\u2028`",
      "#! reserve(1)\nconst a = 1;",
      'import { reserve } from "./pool.ts";\rexport default reserve\rconst other = 1;',
      'import { reserve } from "./pool.ts";\r\nexport default reserve\r\nconst other = 1;',
      'import { reserve } from "./pool.ts";\u2028export default reserve\u2028const other = 1;',
      'import { reserve } from "./pool.ts";\u2029export default reserve\u2029const other = 1;',
      'import { reserve } from "./pool.ts";\nexport default reserve /*\r*/ const other = 1;',
      'import { reserve } from "./pool.ts";\nexport default reserve\n++other;',
      'import { reserve } from "./pool.ts";\nexport default reserve\n--other;',
      'import { reserve } from "./pool.ts";\nexport default reserve\n!other;',
      'import { reserve } from "./pool.ts";\nexport default reserve\n"other";',
      'import { reserve } from "./pool.ts";\nexport default reserve\ninside();',
      'import { reserve } from "./pool.ts";\nexport default reserve // a\n// (1)\n',
      'declare module "x" { import reserve = pool.reserve; export default reserve }',
    ],
    (text) => ["ts", text, ["unwired-entrypoint"]] as const
  ),
  ...Arr.map(
    [
      'import\n  { reserve } from "./pool.ts"\nreserve(1)\n',
      'import "./pool.ts"\nreserve(1)\n',
      `import "./pool.ts"\nreserve /*${Str.repeat(20_000)(" x\n")}*/ (1)\n`,
      'import * as pool from "./pool.ts"\npool.reserve(1)\n',
      'import { reserve } from "./pool.ts";\nexport default reserve(1);',
      'import { reserve } from "./pool.ts";\nexport const f = reserve;',
      'const f = [...typeof /"/u]; reserve(1);',
      "const f = (a + b) / 2 / reserve(1);",
      "const f = a! / 2 + b! / reserve(1);",
      'const s = "a\\\r\nb"; reserve(1);',
      "const caf\\u{e9} = `${x\\u{61}}`; reserve(1);",
      "const f = {} / reserve(1);",
      "const f = o.of / 2 + o.void / reserve(1);",
      ...Arr.map(
        [
          "\n  (1)",
          "\r(1)",
          "\u2028(1)",
          " // a\n\n  /* b */ (1)",
          "\n[0]",
          "\n.x",
          "\n?.x",
          "\n? 1 : 2",
          "\n`a`",
          "\n+ 1",
          "\n- 1",
          "\n* 1",
          "\n/ 1",
          "\n% 1",
          "\n< 1",
          "\n> 1",
          "\n== 1",
          "\n!== 1",
          "\n&& 1",
          "\n|| 1",
          "\n^ 1",
          "\nin x",
          "\ninstanceof x",
        ],
        (rest) =>
          `import { reserve } from "./pool.ts"\nexport default reserve${rest}`
      ),
    ],
    (text) => ["ts", text, []] as const
  ),
  ...Arr.map(
    [
      `const f = {} / ${STRING};`,
      `const f = of / ${STRING};`,
      `const f = await / ${STRING};`,
      `const f = g<a> / ${STRING};`,
      `const f = x as void / ${STRING};`,
      `const f = x as extends / ${STRING};`,
      `const f = x as in / ${STRING};`,
      `const f = x satisfies do / ${STRING};`,
      `const f = {}! / ${STRING};`,
      `const f = of! / ${STRING};`,
      `function* f() { yield /"/u.x; ${HIDDEN}\n}`,
      `let x\n/"/u.test(y); ${HIDDEN}`,
      `let x: number[]\n/"/u.test(y); ${HIDDEN}`,
      `let x: number // a\n/"/u.test(y); ${HIDDEN}`,
      `import "m" /*\n*/ /"/u.test(y); ${HIDDEN}`,
      `for (;;) { break\n/"/u.test(y); ${HIDDEN}\n}`,
      "reserve(1); const f = 1 <!-- 2",
      "reserve(1)\n--> 2",
      "reserve(1); const f = (1];",
      "reserve(1); const f = [1);",
      "reserve(1); const f = (1};",
      "reserve(1); const f = (1;",
      "reserve(1); const f = 1 + / 2;",
      "reserve(1); const f = \\x;",
    ],
    (text) => ["ts", text, ["unresolved-source"]] as const
  ),
  ...Arr.map(
    [
      `const f = <b></b>; const s = ${STRING};`,
      'const f = <p>"</p>; const s = " reserve(1) //";',
      "const f = <p>reserve(1)</p>;",
      "const f = x &&\n <p title={reserve(1)} />;",
      "const f = <T,>(x: T) => reserve(1);",
      "reserve(1); let x\n<p />",
    ],
    (text) => ["tsx", text, ["unresolved-source"]] as const
  ),
  ["tsx", "const f = g<string>(reserve(1) < 2);", []],
  ["tsx", "const f = (a\n  < b) && 1 << reserve(1);", []],
  ["tsx", "const f = 1 < /reserve(1)/.source.length;", ["unwired-entrypoint"]],
  ["ts", "const f = <T>(x: T) => reserve(1);", []],
  ["ts", "const f = `${{ a: `${reserve(1)}` }}`;", []],
  ["rs", "// a\r reserve(1)", ["unwired-entrypoint"]],
  ["rs", "reserve(1); /* open", ["unresolved-source"]],
  ["rs", "#![no_std] fn f() { reserve(1); }", []],
  ["ts", "const reserved = 1; const $reserve = 2;", ["unwired-entrypoint"]],
  ["ts", "const s = `reserve(1)", ["unresolved-source"]],
  ["ts", "reserve(1); /* open", ["unresolved-source"]],
  ["ts", "reserve(1); const s = `${1", ["unresolved-source"]],
  ["ts", 'reserve(1); const s = "open', ["unresolved-source"]],
  ["rs", "fn f() { reserve(1); }", []],
  ["rs", "fn f<'a>(x: &'a str) { reserve(1); }", []],
  ["rs", "fn f() { let q = '\"'; reserve(1); }", []],
  ["rs", "/* a /* b */ c */ fn f() { reserve(1); }", []],
  ["rs", "/* a /* b */ reserve(1); */", ["unwired-entrypoint"]],
  ["rs", 'fn f() { let s = "reserve(1)"; }', ["unwired-entrypoint"]],
  ["rs", 'fn f() { let s = r#"a " reserve(1)"#; }', ["unwired-entrypoint"]],
  ["rs", "pub use crate::pool::reserve;", ["unwired-entrypoint"]],
  ["rs", 'fn f() { reserve(1); let s = "open; }', ["unresolved-source"]],
];

const TEXT = '"caps every reservation"';
const EXPECTATIONS: ReadonlyArray<readonly [text: string, live: boolean]> = [
  ...Arr.map(
    [
      `run(${TEXT});`,
      `new Label(${TEXT});`,
      `typeof run(${TEXT});`,
      `it.each([[1], [2]])(${TEXT}, run);`,
      `names[0](${TEXT});`,
      `run<Array<number>>(${TEXT});`,
      `seen.delete(${TEXT});`,
      `run!(${TEXT});`,
      `caf\u00e9Test(${TEXT});`,
      `\u00e9Test(${TEXT});`,
      `run<Caf\u00e9>(${TEXT});`,
      `run<"a">(${TEXT});`,
      `const f = run(${TEXT});`,
      `const f = run<A>(${TEXT});`,
      `const f = a.any<A>(${TEXT});`,
      `run\n  (${TEXT});`,
      `run // a\n  (${TEXT});`,
      `run\r(${TEXT});`,
      `it.each(rows)\n  (${TEXT}, run);`,
      `it\n  .each(rows)\n  (${TEXT}, run);`,
      `it?.skip\n  (${TEXT}, run);`,
      `names[0]\n  (${TEXT});`,
      `run<A>\n  (${TEXT});`,
      `{ run\n(${TEXT}); }`,
      `if (ready) {} run\n(${TEXT});`,
      `const f = (run\n(${TEXT}));`,
      `let x: A\nrun\n(${TEXT});`,
      `let x: A[]\nrun\n(${TEXT});`,
      `import "m"\nrun\n(${TEXT});`,
      `const f = async () => { return run\n(${TEXT}); };`,
      `const f = async () => { await run\n(${TEXT}); };`,
      `const f = () => { throw 1 }; new Label\n(${TEXT});`,
    ],
    (text) => [text, true] as const
  ),
  ...Arr.map(
    [
      ...Arr.map(
        [
          "typeof",
          "void",
          "delete",
          "await",
          "new",
          "yield",
          "return",
          "throw",
          "case",
          "key in",
          "key instanceof",
          "key as",
          "key satisfies",
          "!",
          "-",
          "1 >",
          "key < 2 && 3 >",
          "key >",
          "() =>",
        ],
        (operator) => `const unused = ${operator} (${TEXT});`
      ),
      ...Arr.map(
        [
          "export let label: string",
          "export let label",
          "let\nlabel",
          "var a, label",
          "var a,\nlabel",
          "let label: Foo",
          "let label:\nFoo",
          "let label: a.Foo",
          "let label: a\n.Foo",
          "let label: Foo[]",
          "let label: Foo<A>",
          "let label: typeof run",
          "let label: typeof\nrun",
          "let label: keyof\nFoo",
          "let label: A | Foo",
          "let label: A &\nFoo",
          "let label: () => Foo",
          "let label: () =>\nFoo",
          "let label: A extends B ? A : Foo",
          "declare const label: Foo",
          "declare function label(): Foo",
          "declare function label(a: A): asserts a",
          "type T = Foo",
          "type T =\nFoo",
          "type T = Foo // a",
          "import label = a.b",
          "export as namespace Foo",
          'import label = require("m")',
          "const f = a as Foo",
          "const f = a satisfies\nFoo",
          "for (;;) { break label } debugger",
          "debugger",
        ],
        (declared) => `${declared}\n(${TEXT});`
      ),
      `let label: string\r(${TEXT});`,
      `let label: string\u2028(${TEXT});`,
      `let label: string\u2029(${TEXT});`,
      `let label: string /*\n*/ (${TEXT});`,
      `let label: Foo\n<A>(${TEXT});`,
      `const f = a as any<b>(${TEXT});`,
      `const f = a as string <b> (${TEXT});`,
      `const unused = [...typeof (${TEXT})];`,
      `for (const key of (${TEXT})) run();`,
      `if (ready) (${TEXT});`,
      `while (ready) (${TEXT});`,
      `switch (${TEXT}) {}`,
      `(${TEXT});`,
      `function unused(label = ${TEXT}) {}`,
      `function* unused(label = ${TEXT}) {}`,
      `function caf\u00e9Test(label = ${TEXT}) {}`,
      `function caf\\u00e9Test(label = ${TEXT}) {}`,
      `function caf\\u{e9}Test(label = ${TEXT}) {}`,
      `function a\u200dTest(label = ${TEXT}) {}`,
      `function \u{20000}Test(label = ${TEXT}) {}`,
      `run((${TEXT}));`,
    ],
    (text) => [text, false] as const
  ),
];

const CORRUPT: ReadonlyArray<(json: string) => string> = [
  () => "",
  () => "[]",
  (s) => `{"schemaVersion":"x",${Str.slice(1)(s)}`,
  (s) => `${Str.slice(0, -1)(s)},"waive":true}`,
  swap('"anchor":', '"anker":'),
  swap("seam-manifest-ratchet/1", "seam-manifest-ratchet/2"),
  swap("src/pool0.ts", "../pool0.ts"),
  swap("src/pool0-app.ts", "src/pool0.ts"),
  swap("src/pool0.ts", "src//pool0.ts"),
  swap("src/pool0.ts", "/src/pool0.ts"),
  swap('"id":"pool1"', '"id":"pool0"'),
  swap("pool1-reserve", "pool0-reserve"),
  swap("pool1-uncapped", "pool0-uncapped"),
  swap(
    '"kind":"invariant","name":"pool0.solvent"',
    '"kind":"theorem","name":"pool0.capped"'
  ),
  swap('"reason":"r"', '"reason":" "'),
  swap('"minVectors":1,', '"minVectors":1.00000000000000001,'),
  swap('"minVectors":1,', '"minVectors":1.0,'),
  swap('"minVectors":1,', '"minVectors":10e-1,'),
  swap('"minVectors":1,', '"min\\u0056ectors":1.0,'),
  swap('"exitCode":0,', '"exitCode":1e-400,'),
  swap('"exitCode":0,', '"exitCode":-0,'),
  swap('"rust":{"out":0}', '"rust":{"out":9007199254740993}'),
  swap('"rust":{"out":0}', '"rust":{"out":1.00000000000000001}'),
  swap(
    '"kind":"theorem","name":"pool0.capped"',
    '"kind":"theorem","name":"pool0.capped#statement=x"'
  ),
];

describe("seam manifest ratchet", () => {
  it.effect(
    "reports exactly the violation codes each weakened seam causes",
    () =>
      checkTapeRuns({
        seed: 0x0287_2001,
        runs: NAMES.length * 3,
        concurrency: 1,
        gen: (t, run) => {
          const w = genWorld(t);
          return {
            name: Arr.getUnsafe(NAMES, run % NAMES.length),
            w,
            id: t.pick(Arr.map(w.seams, (s) => s.id)) ?? "pool0",
          };
        },
        prop: ({ name, w, id }) =>
          Effect.sync(() => {
            const [inject, codes]: readonly [Fault, ReadonlyArray<Code>] =
              FAULTS[name];
            const next = inject(w, id);
            const v = judge(requestOf(next), sourcesOf(next));
            assert.deepStrictEqual(
              codesOf(v),
              [...codes],
              `${name}: ${JSON.stringify(v.violations)}`
            );
            assert.strictEqual(v.anchor, "base-manifest");
            assert.strictEqual(
              v.replaced.length,
              name === "replacedGuarantee" ||
                name === "replacementReused" ||
                name === "repinnedStatement"
                ? 1
                : 0
            );
            if (name !== "intact") return;
            const floor = w.seams[0]?.parity[0]?.minVectors ?? 0;
            assert.strictEqual(v.totals.controlsKilled, w.seams.length * 2);
            assert.strictEqual(v.totals.guarantees, w.seams.length * 2);
            assert.isAtLeast(v.totals.parityVectors, w.seams.length * floor);
            assert.strictEqual(v.parity.length, w.seams.length * 2);
          }),
      }),
    30_000
  );

  it.effect(
    "counts a use only when the entrypoint appears in executable code",
    () =>
      checkTapeRuns({
        seed: 0x0287_2002,
        runs: USES.length,
        concurrency: 1,
        gen: (t, run) => ({
          w: genWorld(t),
          use: Arr.getUnsafe(USES, run),
        }),
        prop: ({ w, use: [kind, text, codes] }) =>
          Effect.sync(() => {
            const path =
              kind === "rs" ? "rust/src/pool0_app.rs" : `src/pool0-app.${kind}`;
            const moved = editSeam(w, "pool0", (seam) => ({
              ...seam,
              entrypoints: nonEmpty(
                Arr.map(seam.entrypoints, (e) => ({
                  ...e,
                  exercisedBy: nonEmpty(
                    Arr.map(e.exercisedBy, (p) =>
                      p === "src/pool0-app.ts" && kind === "tsx" ? path : p
                    )
                  ),
                }))
              ),
            }));
            const next = editFile(
              { ...moved, base: moved.seams },
              path,
              () => text
            );
            const v = judge(requestOf(next), sourcesOf(next));
            assert.deepStrictEqual(codesOf(v), [...codes], text);
          }),
      }),
    30_000
  );

  it.effect(
    "accepts an expected failure only inside the arguments of a call",
    () =>
      checkTapeRuns({
        seed: 0x0287_2004,
        runs: EXPECTATIONS.length,
        concurrency: 1,
        gen: (t, run) => ({
          w: genWorld(t),
          expectation: Arr.getUnsafe(EXPECTATIONS, run),
        }),
        prop: ({ w, expectation: [text, live] }) =>
          Effect.sync(() => {
            const next = editFile(
              w,
              "test/pool0.test.ts",
              (s) => `${swap("caps every reservation", "works")(s)}${text}\n`
            );
            const v = judge(requestOf(next), sourcesOf(next));
            assert.deepStrictEqual(
              codesOf(v),
              live ? [] : ["unwired-control"],
              text
            );
          }),
      }),
    30_000
  );

  it.effect(
    "refuses stale evidence, repeated sources, and malformed envelopes",
    () =>
      checkTapeRuns({
        seed: 0x0287_2003,
        runs: CORRUPT.length,
        concurrency: 1,
        gen: (t, run) => ({
          w: genWorld(t),
          corrupt: Arr.getUnsafe(CORRUPT, run),
        }),
        prop: ({ w, corrupt }) =>
          Effect.sync(() => {
            const request: C.SeamRatchetRequest = {
              ...requestOf(w),
              anchor: { _tag: "bootstrap", reason: "r" },
            };
            const sources = sourcesOf(w);
            const first = judge(request, sources);
            assert.isTrue(first.accepted, JSON.stringify(first.violations));
            assert.strictEqual(first.anchor, "bootstrap");

            const json = JSON.stringify(request);
            const plain = C.decodeSeamRatchetRequestJson(json);
            assert.isTrue(Result.isSuccess(plain));
            for (const exact of ["0.0", "0.1", "1.50", "1e3", "-2.5E-3"])
              assert.isTrue(
                Result.isSuccess(
                  C.decodeSeamRatchetRequestJson(
                    swap('"rust":{"out":0}', `"rust":{"out":${exact}}`)(json)
                  )
                ),
                exact
              );
            const manifest = JSON.stringify(request.manifest);
            assert.isTrue(Result.isSuccess(C.decodeSeamManifestJson(manifest)));
            assert.deepStrictEqual(
              C.decodeSeamManifestJson(
                swap(
                  '"minVectors":1,',
                  '"minVectors":1.00000000000000001,'
                )(manifest)
              ),
              Result.fail("JSON number is not exact: 1.00000000000000001")
            );
            for (const [lexeme, reason] of [
              ["9007199254740993", "is not exact: 9007199254740993"],
              ["1.00000000000000001", "is not exact: 1.00000000000000001"],
              ["1e-400", "is not exact: 1e-400"],
              ["9007199254740992", "9007199254740992 does not survive"],
              ["-0", "-0 does not survive"],
            ] as const) {
              const unsafe = C.decodeSeamRatchetRequestJson(
                swap('"rust":{"out":0}', `"rust":{"out":${lexeme}}`)(json)
              );
              assert.isTrue(Result.isFailure(unsafe), lexeme);
              if (Result.isFailure(unsafe))
                assert.include(unsafe.failure, `JSON number ${reason}`);
            }
            const broken = C.decodeSeamRatchetRequestJson(corrupt(json));
            assert.isTrue(
              Result.isFailure(broken),
              Str.slice(0, 200)(corrupt(json))
            );

            const drifted = Arr.map(sources, (s, i) =>
              i === 0 ? { ...s, content: `${s.content ?? ""}\n` } : s
            );
            assert.deepStrictEqual(codesOf(judge(request, drifted)), [
              "stale-evidence",
            ]);
            const foreign = {
              ...request,
              evidence: {
                ...request.evidence,
                manifestDigest: C.sha256Digest("other"),
              },
            };
            assert.deepStrictEqual(codesOf(judge(foreign, sources)), [
              "stale-evidence",
            ]);
            assert.deepStrictEqual(
              codesOf(judge(request, [...sources, ...sources])),
              ["invalid-input"]
            );
            assert.deepStrictEqual(codesOf(C.refuseSeamRatchet("unreadable")), [
              "invalid-input",
            ]);
          }),
      }),
    30_000
  );
});
