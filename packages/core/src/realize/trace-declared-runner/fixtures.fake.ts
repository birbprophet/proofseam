import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import { assert } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import { encodeTraceJson } from "@proofseam/core/contract";
import {
  MAX_DECLARED_STDERR_BYTES,
  runDeclaredTraceSuite,
} from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as S from "effect/String";

export const REPO_ROOT = path.resolve(
  path.dirname(fileURLToPath(import.meta.url)),
  "../../../../.."
);
export const SH_BIN = "/bin/sh";

export const readUtf8 = (file: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(file));

export const withTempDir = <X, Err>(fn: (dir: string) => E.Effect<X, Err>) =>
  E.acquireUseRelease(
    E.sync(() => fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-tr-"))),
    fn,
    (dir) => E.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

const writeFile = (dir: string, rel: string, content: string | Uint8Array) => {
  const full = path.join(dir, rel);
  fs.mkdirSync(path.dirname(full), { recursive: true });
  fs.writeFileSync(full, content);
  return full;
};

const tomlStr = (s: string) => JSON.stringify(s);
const tomlArgv = (argv: ReadonlyArray<string>) =>
  `[${A.join(A.map(argv, tomlStr), ", ")}]`;

export const makeToml = (opts: {
  readonly name?: string;
  readonly reference: ReadonlyArray<string>;
  readonly candidate: ReadonlyArray<string>;
  readonly rows?: string;
  readonly timeoutMs?: number;
  readonly maxBytes?: number;
  readonly extra?: string;
}) => `[[trace-diff]]
name = ${tomlStr(opts.name ?? "sample")}
reference = ${tomlArgv(opts.reference)}
candidate = ${tomlArgv(opts.candidate)}
rows = ${opts.rows ?? "3"}
timeout_ms = ${String(opts.timeoutMs ?? 15_000)}
max_bytes = ${String(opts.maxBytes ?? 8192)}
fields = [
  { name = "u", type = "u64" },
  { name = "i", type = "i64" },
  { name = "x", type = "float", comparator = "abs", epsilon = 0.125, range = { min = -10, max = 100 } },
  { name = "q", type = "quaternion", comparator = "angle", epsilon = 0.125 },
  { name = "hit", type = "boolean" },
]
must_hit = [{ name = "start", field = "hit", value = true }]
faults = [{ name = "scale", tick = 0, field = "x", value = 50 }]
${opts.extra ?? ""}`;

export const PRODUCER_SCRIPT = `mode="\${1:-ok}"
arg="\${2:-}"
arg2="\${3:-}"

emit_row() {
  t="$1"
  mut="\${2:-}"
  case "$t" in
    0) u=18446744073709551610; i=-1; x=0; hit=true; mu=18446744073709551609; mi=-2; mx=5; mhit=false ;;
    1) u=18446744073709551611; i=0; x=0.25; hit=false; mu=18446744073709551610; mi=-1; mx=5.25; mhit=true ;;
    2) u=18446744073709551612; i=1; x=0.5; hit=false; mu=18446744073709551611; mi=0; mx=5.5; mhit=true ;;
    3) u=18446744073709551613; i=2; x=0.75; hit=false; mu=18446744073709551612; mi=1; mx=5.75; mhit=true ;;
  esac
  q='[1,0,0,0]'
  case "$mut" in
    u) u="$mu" ;;
    i) i="$mi" ;;
    x) x="$mx" ;;
    q) q='[0,1,0,0]' ;;
    hit) hit="$mhit" ;;
  esac
  printf '{"tick":%s,"state":{"u":"%s","i":"%s","x":%s,"q":%s,"hit":%s}}\\n' "$t" "$u" "$i" "$x" "$q" "$hit"
}

emit_full() {
  emit_row 0
  emit_row 1
  emit_row 2
}

emit_ranged() {
  emit_full
  printf '{"end":3}\\n'
}

case "$mode" in
  ok)
    emit_full
    ;;
  ok-ranged)
    emit_ranged
    ;;
  mutate)
    target="\${arg%%:*}"
    field="\${arg#*:}"
    for t in 0 1 2; do
      if [ "$t" = "$target" ]; then emit_row "$t" "$field"; else emit_row "$t"; fi
    done
    ;;
  empty-output)
    ;;
  mid-row)
    printf '{"tick":0,"state":{"'
    ;;
  missing-newline)
    emit_row 0
    emit_row 1
    printf '{"tick":2,"state":{"u":"18446744073709551612","i":"1","x":0.5,"q":[1,0,0,0],"hit":false}}'
    ;;
  missing-trailer)
    emit_full
    ;;
  wrong-trailer)
    emit_full
    printf '{"end":4}\\n'
    ;;
  after-trailer-row)
    emit_ranged
    emit_row 3
    ;;
  after-trailer-blank)
    emit_ranged
    printf '\\n'
    ;;
  after-trailer-garbage)
    emit_ranged
    printf 'trailing\\n'
    ;;
  too-few-rows)
    emit_row 0
    emit_row 1
    ;;
  too-many-rows)
    emit_full
    emit_row 3
    ;;
  invalid-utf8)
    printf '\\377\\376\\n'
    ;;
  nonzero-after-complete)
    emit_full
    printf 'late failure on stderr\\n' >&2
    exit 7
    ;;
  killed-after-complete)
    (emit_full)
    kill -KILL $$
    sleep 5
    ;;
  slow-timeout)
    (emit_full)
    sleep 5
    ;;
  silent-timeout)
    sleep 5
    ;;
  stdout-overflow)
    n=$((arg + 1))
    chunk="xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"
    while [ "$n" -ge 32 ]; do
      printf '%s' "$chunk"
      n=$((n - 32))
    done
    while [ "$n" -gt 0 ]; do
      printf 'x'
      n=$((n - 1))
    done
    ;;
  stdout-infinite)
    c="yyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyy"
    c="$c$c$c$c$c$c$c$c"
    c="$c$c$c$c$c$c$c$c"
    while printf '%s' "$c"; do :; done
    ;;
  stderr-only)
    printf 'only stderr message\\n' >&2
    ;;
  stderr-long-ok)
    z="zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"
    z="$z$z$z$z$z$z$z$z"
    z="$z$z$z$z$z$z$z$z"
    printf 'ERR_HEAD:%s%s:ERR_TAIL' "$z" "$z" >&2
    emit_full
    ;;
  stderr-overflow)
    emit_full
    e="eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee"
    e="$e$e$e$e$e$e$e$e"
    e="$e$e$e$e$e$e$e$e"
    e="$e$e$e$e$e$e$e$e"
    n=$((arg + 1024))
    while [ "$n" -gt 0 ]; do
      printf '%s' "$e" >&2
      n=$((n - 16384))
    done
    ;;
  orphan-with-stdout)
    sleep 10 </dev/null 2>/dev/null &
    pid=$!
    if [ -n "$arg" ]; then printf '%s' "$pid" > "$arg"; fi
    emit_full
    ;;
  orphan-detached-stdio)
    sleep 10 </dev/null >/dev/null 2>&1 &
    pid=$!
    if [ -n "$arg" ]; then printf '%s' "$pid" > "$arg"; fi
    emit_full
    ;;
  waited-child-ok)
    true </dev/null >/dev/null 2>&1 &
    wait "$!" || exit 1
    emit_full
    ;;
  echo-env-arg)
    if [ -n "\${PROOFSEAM_TRACE_NAME+x}" ]; then jn="\\"$PROOFSEAM_TRACE_NAME\\""; else jn="null"; fi
    if [ -n "\${PROOFSEAM_TRACE_MAX_TICKS+x}" ]; then jmt="\\"$PROOFSEAM_TRACE_MAX_TICKS\\""; else jmt="null"; fi
    if [ -n "\${PROOFSEAM_TRACE_ROWS_MIN+x}" ]; then jrmin="\\"$PROOFSEAM_TRACE_ROWS_MIN\\""; else jrmin="null"; fi
    if [ -n "\${PROOFSEAM_TRACE_ROWS_MAX+x}" ]; then jrmax="\\"$PROOFSEAM_TRACE_ROWS_MAX\\""; else jrmax="null"; fi
    printf '{"arg":"%s","name":%s,"maxTicks":%s,"rowsMin":%s,"rowsMax":%s}' "$arg" "$jn" "$jmt" "$jrmin" "$jrmax" > "$arg2"
    emit_full
    ;;
esac
`;

const pidAlive = (pid: number): boolean =>
  R.match(
    R.try(() => process.kill(pid, 0)),
    {
      onSuccess: () => true,
      onFailure: () => false,
    }
  );

const isTimeoutMode = (mode: string) =>
  mode === "slow-timeout" ||
  mode === "silent-timeout" ||
  mode === "orphan-with-stdout";

const runFaultScenarios = (
  dir: string,
  script: string,
  scenarios: ReadonlyArray<{
    readonly mode: string;
    readonly code: string;
    readonly ranged: boolean;
  }>
) =>
  E.gen(function* () {
    const maxBytes = 1024;
    const runOne = (s: {
      readonly mode: string;
      readonly code: string;
      readonly ranged: boolean;
    }) =>
      E.gen(function* () {
        const pidFile = path.join(dir, `${s.mode}.pid`);
        let arg = "";
        if (s.mode === "stdout-overflow") arg = String(maxBytes);
        else if (s.mode === "stderr-overflow")
          arg = String(MAX_DECLARED_STDERR_BYTES);
        else if (S.startsWith("orphan-")(s.mode)) arg = pidFile;
        const src = makeToml({
          reference: [SH_BIN, script, s.ranged ? "ok-ranged" : "ok"],
          candidate: [SH_BIN, script, s.mode, arg],
          rows: s.ranged ? "{ min = 1, max = 4 }" : "3",
          timeoutMs: isTimeoutMode(s.mode) ? 1000 : 15_000,
          maxBytes,
        });
        const res = yield* runDeclaredTraceSuite({
          source: src,
          configPath: "proofseam.toml",
          cwd: dir,
        });
        const orphan =
          s.mode === "orphan-detached-stdio" || s.mode === "orphan-with-stdout"
            ? (() => {
                const pid = Number(S.trim(readUtf8(pidFile)));
                return { pid, alive: pidAlive(pid) };
              })()
            : undefined;
        return [s.mode, { res, orphan }] as const;
      });
    const fast = A.filter(scenarios, (s) => !isTimeoutMode(s.mode));
    const timed = A.filter(scenarios, (s) => isTimeoutMode(s.mode));
    const fastOutcomes = yield* E.forEach(fast, runOne, { concurrency: 2 });
    const timedOutcomes = yield* E.forEach(timed, runOne, { concurrency: 1 });
    const outcomes = new Map([...fastOutcomes, ...timedOutcomes]);
    const result = yield* exhaustive({
      axes: { s: scenarios },
      prop: ({ s }) =>
        E.sync(() => {
          const outcome = outcomes.get(s.mode);
          assert.isDefined(outcome, s.mode);
          const { res, orphan } = outcome;
          assert.isFalse(res.ok, s.mode);
          assert.strictEqual(res.counts.refused, 1, s.mode);
          const c = res.comparisons[0];
          assert.isDefined(c, s.mode);
          assert.strictEqual(c.verdict, "refused", s.mode);
          assert.isNotNull(c.refusal, s.mode);
          assert.strictEqual(
            c.refusal.code,
            s.code,
            `${s.mode}: ${encodeTraceJson(c.refusal)}`
          );
          assert.strictEqual(
            c.refusal.side,
            "candidate",
            `${s.mode}: ${encodeTraceJson(c.refusal)}`
          );
          if (s.mode === "stdout-overflow") {
            assert.include(c.refusal.message, "max_bytes");
          }
          if (s.mode === "stderr-only") {
            assert.include(c.stderr?.candidate ?? "", "only stderr message");
          }
          if (s.mode === "nonzero-after-complete") {
            assert.include(c.refusal.message, "7");
            assert.include(c.stderr?.candidate ?? "", "late failure");
          }
          if (s.mode === "orphan-detached-stdio") {
            assert.include(c.refusal.message, "child");
          }
          if (
            s.mode === "orphan-detached-stdio" ||
            s.mode === "orphan-with-stdout"
          ) {
            assert.isDefined(orphan, s.mode);
            assert.isTrue(Number.isInteger(orphan.pid) && orphan.pid > 1);
            assert.isFalse(
              orphan.alive,
              `${s.mode} leaked pid ${String(orphan.pid)}`
            );
          }
        }),
    });
    assert.strictEqual(result._tag, "Passed", encodeTraceJson(result));
  });

export const traceDeclaredRunnerOps = { writeFile, runFaultScenarios };
