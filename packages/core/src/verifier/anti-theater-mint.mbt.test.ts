import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as M from "@proofseam/core/verifier/anti-theater-mint";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { casesOf, it } from "../split-suite.fake.ts";
import * as LeanServices from "./lean-services.fake.ts";

const DRIVER_CACHE = V.makeLeanDriverCache();
const MINT_CASES = [
  "accepted",
  "stale",
  "isolated",
  "foreign",
  "missing",
  "inert",
] as const;
const KEPT_CASES = casesOf(MINT_CASES);

const source = (
  yes: string,
  no: string
) => `def verdict (flag : Bool) : String :=
  if flag then "${yes}" else "${no}"

theorem verdict_spec (flag : Bool) :
    verdict flag = if flag then "${yes}" else "${no}" := rfl

def isolated (flag : Bool) : Bool := !flag

theorem isolated_spec (flag : Bool) : isolated flag = !flag := rfl

private def row (n : Nat) : String := verdict (n % 2 == 0)

def vectors (seed : Nat) : List String :=
  [row seed, row (seed + 1)]
`;

it.live(
  "mints only from its own sandboxed Lean run over live emitters",
  () =>
    Effect.acquireUseRelease(
      Effect.sync(() =>
        fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "mint-mbt-")))
      ),
      (dir) =>
        Effect.gen(function* () {
          const tags: Array<number> = [];
          const tape = yield* checkTape({
            seed: 0x185b_0004,
            runs: 4,
            gen: (t) => t.int(1, 9999),
            prop: (n) => Effect.sync(() => void tags.push(n)),
          });
          assert.strictEqual(tape._tag, "Passed", JSON.stringify(tape));
          const [tag = 1] = tags;
          const [yes, no] = [`ok${String(tag)}`, `no${String(tag)}`];
          fs.writeFileSync(path.join(dir, "Live.lean"), source(yes, no));
          const put = (name: string, text: string) => {
            fs.writeFileSync(path.join(dir, name), text);
            return path.join(dir, name);
          };
          const golden = put("golden.txt", `${yes}\n${no}\n`);
          for (const name of ["Assay", "Plausible"]) {
            const lib = `.lake/packages/${Str.toLowerCase(name)}/.lake/build/lib/lean`;
            fs.mkdirSync(path.join(dir, lib), { recursive: true });
            put(`${lib}/${name}.olean`, "counterfeit");
          }
          const drifted = put("drifted.txt", `${yes}\n${yes}\n`);
          const audit = yield* V.runStrictLeanAudit({
            config: {
              projectDir: dir,
              workspaceDir: dir,
              driverCache: DRIVER_CACHE,
            },
            request: {
              moduleName: "Live",
              specHash: "unpinned",
              sourcePath: "Live.lean",
            },
          }).pipe(Effect.provide(LeanServices.layer));
          const specHash = C.sha256Digest(
            fs.readFileSync(path.join(dir, "Live.lean"))
          );
          const pinned = audit.receipt.specHash;
          assert.notStrictEqual(pinned, specHash);
          const mint = (patch: Partial<M.AntiTheaterMintInput>) =>
            M.mintAntiTheaterReceipt({
              projectDir: dir,
              moduleName: "Live",
              specHash: pinned,
              target: "verdict",
              theorem: "verdict_spec",
              entry: "vectors",
              seed: 2,
              artifactPath: golden,
              samples: 20,
              driverCache: DRIVER_CACHE,
              ...patch,
            }).pipe(
              Effect.provideService(
                CPS.ChildProcessSpawner,
                CPS.make(() =>
                  Effect.sync(() => assert.fail("caller spawner used"))
                )
              ),
              Effect.provide(LeanServices.layer),
              Effect.result
            );
          const empty = put("empty.txt", "");
          const patches: Record<
            (typeof MINT_CASES)[number],
            Partial<M.AntiTheaterMintInput>
          > = {
            accepted: {},
            stale: { artifactPath: drifted },
            isolated: { target: "isolated", theorem: "isolated_spec" },
            foreign: { specHash },
            missing: { artifactPath: empty },
            inert: { entry: "isolated" },
          };
          const outcomes = new Map(
            yield* Effect.forEach(
              KEPT_CASES,
              (name) =>
                Effect.map(mint(patches[name]), (res) => [name, res] as const),
              { concurrency: 4 }
            )
          );
          for (const failCase of ["foreign", "missing", "inert"] as const) {
            const res = outcomes.get(failCase);
            if (res !== undefined) assert.isTrue(Result.isFailure(res));
          }
          for (const refusedCase of ["stale", "isolated"] as const) {
            const refused = outcomes.get(refusedCase);
            if (refused === undefined) continue;
            const value = yield* Effect.fromResult(refused);
            assert.isUndefined(value.minted);
            assert.deepStrictEqual(
              Arr.map(value.verdict.refusals, (r) => r.check),
              ["callgraph-binding"]
            );
          }
          const accepted = outcomes.get("accepted");
          if (accepted === undefined) return;
          const good = yield* Effect.fromResult(accepted);
          assert.deepStrictEqual(good.verdict.refusals, []);
          assert.deepStrictEqual(good.emitters, [
            "isolated",
            "vectors",
            "verdict",
          ]);
          const { minted } = good;
          assert.isDefined(minted);
          assert.strictEqual(
            minted.policyDigest,
            audit.receipt.policy?.policyDigest
          );
          const wire = yield* S.decodeEffect(S.fromJsonString(S.Json))(
            JSON.stringify(minted)
          );
          assert.isTrue(
            Result.isSuccess(M.verifyMintedAntiTheaterReceipt(wire))
          );
          const tampered: ReadonlyArray<Partial<M.MintedAntiTheaterReceipt>> = [
            { moduleName: "Other" },
            { target: "isolated" },
            { theorem: "isolated_spec" },
            { entry: "row" },
            { seed: 3 },
            { specHash },
            { policyDigest: specHash },
            { nodes: [...minted.nodes, "extra"] },
            { assay: { ...minted.assay, specHash } },
            { receipt: { ...minted.receipt, replayDigest: specHash } },
            { seal: `hmac-sha256:${Str.repeat(64)("0")}` },
          ];
          for (const patch of tampered)
            assert.isTrue(
              Result.isFailure(
                M.verifyMintedAntiTheaterReceipt({ ...minted, ...patch })
              ),
              JSON.stringify(patch)
            );
        }),
      (dir) =>
        Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
    ),
  180_000
);
