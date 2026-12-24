import { spawnSync } from "node:child_process";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

import { commandEnforced } from "../../src/contract/shell-scan.ts";

const GATE = "gate run all";
const PRELUDE = "gate() { return 7; }\nON=1\n";

const WRAPPERS = {
  same: (s: string) => s,
  strict: (s: string) => `set -euo pipefail\n${s}`,
  before: (s: string) => `cd .\n${s}`,
  after: (s: string) => `${s}\necho done`,
  sequence: (s: string) => `${s}; echo done`,
  failing: (s: string) => `${s} || exit 3`,
  block: (s: string) => `if [ -n "$ON" ]; then\n${s}\nfi`,
  otherwise: (s: string) => `if [ -z "$ON" ]; then\n:\nelse\n${s}\nfi`,
  inline: (s: string) => `if test -n "$ON"; then ${s}\nfi`,
  subshell: (s: string) => `(\n${s}\n)`,
  tightSubshell: (s: string) => `(${s})`,
  group: (s: string) => `{\n${s}\n}`,
  loop: (s: string) => `for i in 1 2; do\n${s}\ndone`,
  branch: (s: string) => `case "$ON" in\n1) ${s}\n;;\n*) exit 0 ;;\nesac`,
  earlyBranch: (s: string) => `if [ -z "$ON" ]; then exit 0; fi\n${s}`,
  redirect: (s: string) => `${s} > /dev/null 2>&1`,
  comment: (s: string) => `echo a # don't\n${s}`,
  heredocBefore: (s: string) => `cat <<'EOF' > /dev/null\ndon't (\nEOF\n${s}`,
  quoteBefore: (s: string) => `A="x || y; (" B='}'\n${s}`,
  continued: (s: string) => `cd . \\\n  && cd .\n${s}`,
  cleanup: (s: string) => `trap 'rm -f /nonexistent/x' EXIT\n${s}`,
  relaxed: (s: string) => `set +e\nset -e\n${s}`,
  elseOfFalse: (s: string) => `if false; then\n:\nelse\n${s}\nfi`,
  takenBranch: (s: string) => `if true; then\n${s}\nelse\n:\nfi`,
  liveElif: (s: string) =>
    `if [ -z "$ON" ]; then\nexit 0\nelif [ -n "$ON" ]; then\n${s}\nfi`,
  fileTest: (s: string) => `if [ ! -f /nonexistent/x ]; then\n${s}\nfi`,
  commandTest: (s: string) => `if echo "$ON" | grep -q 1; then\n${s}\nfi`,
  leftSubshell: (s: string) => `(exit 0)\n${s}`,
  failingBlock: (s: string) => `test -n "$ON" || { echo no; exit 1; }\n${s}`,
  leftLoop: (s: string) => `for i in 1; do\nbreak\ndone\n${s}`,
  chained: (s: string) => `cd . && ${s}`,
  innerBreak: (s: string) =>
    `for i in 1; do\nfor j in 1; do\nbreak\ndone\n${s}\ndone`,
  countedBreak: (s: string) =>
    `for h in 1; do\nfor i in 1; do\nfor j in 1; do\nbreak 2\ndone\ndone\n${s}\ndone`,
  evalPlain: (s: string) => `eval "A=1"\n${s}`,
  quotedRestore: (s: string) => `set +e\n"set" -e\n${s}`,
  quotedFailure: (s: string) => `test -n "$ON" || { 'exit' 1; }\n${s}`,
  orTrue: (s: string) => `${s} || true`,
  orColon: (s: string) => `${s} || :`,
  orStatus: (s: string) => `${s} || status=$?`,
  orOther: (s: string) => `${s} || ls > /dev/null`,
  orBlock: (s: string) => `${s} || { echo no; }`,
  background: (s: string) => `${s} &`,
  piped: (s: string) => `${s} | cat`,
  pipedNextLine: (s: string) => `${s} |\ncat`,
  and: (s: string) => `${s} && echo ok\n:`,
  negated: (s: string) => `! ${s}`,
  ignored: (s: string) => `set +e\n${s}\n:`,
  ignoredLong: (s: string) => `set +o errexit\n${s}\n:`,
  echoed: (s: string) => `echo ${s}`,
  echoedPath: (s: string) => `/bin/echo ${s}`,
  echoedWrapped: (s: string) => `command echo ${s}`,
  escapedEcho: (s: string) => `\\echo ${s}`,
  quotedEcho: (s: string) => `"echo" ${s}`,
  joinedEcho: (s: string) => `ec'ho' ${s}`,
  timedEcho: (s: string) => `timeout 5 echo ${s}`,
  cleanEcho: (s: string) => `env -i echo ${s}`,
  variableEcho: (s: string) => `E=echo\n"$E" ${s}`,
  lookedUp: (s: string) => `command -v ${s}`,
  printed: (s: string) => `printf '%s' ${s}`,
  quoted: (s: string) => `echo "${s}"`,
  argued: (s: string) => `test -n "${s}"`,
  noop: (s: string) => `: ${s}`,
  assigned: (s: string) => `A='\n${s}\n'`,
  substituted: (s: string) => `echo $(${s})`,
  ticked: (s: string) => `echo \`${s}\``,
  commented: (s: string) => `# ${s}`,
  document: (s: string) => `cat <<EOF\n${s}\nEOF`,
  condition: (s: string) => `if ${s}; then echo ok; fi`,
  splitCondition: (s: string) => `if\n${s}\nthen\n:\nfi`,
  loopCondition: (s: string) => `while ${s}; do :; done`,
  never: (s: string) => `if false; then\n${s}\nfi`,
  notTrue: (s: string) => `if ! true; then\n${s}\nfi`,
  untilTrue: (s: string) => `until true; do\n${s}\ndone`,
  elseOfTrue: (s: string) => `if true; then\n:\nelse\n${s}\nfi`,
  elifOfTrue: (s: string) =>
    `if true; then\n:\nelif [ -n "$ON" ]; then\n${s}\nfi`,
  elseOfElifTrue: (s: string) =>
    `if [ -z "$ON" ]; then\n:\nelif true; then\n:\nelse\n${s}\nfi`,
  elifFalse: (s: string) =>
    `if [ -z "$ON" ]; then\n:\nelif false; then\n${s}\nfi`,
  elseOfNotFalse: (s: string) => `if ! false; then\n:\nelse\n${s}\nfi`,
  elseOfEqual: (s: string) => `if [ 1 = 1 ]; then\n:\nelse\n${s}\nfi`,
  bodyOfUnequal: (s: string) => `if [ 1 = 2 ]; then\n${s}\nfi`,
  elseOfEcho: (s: string) => `if echo hi; then\n:\nelse\n${s}\nfi`,
  elseOfGroup: (s: string) => `if { true; }; then\n:\nelse\n${s}\nfi`,
  elseOfSubshell: (s: string) => `if (true); then\n:\nelse\n${s}\nfi`,
  elseOfOr: (s: string) => `if true || [ -n "$ON" ]; then\n:\nelse\n${s}\nfi`,
  elseOfLast: (s: string) => `if\nfalse\ntrue\nthen\n:\nelse\n${s}\nfi`,
  elseOfRuntimeLast: (s: string) =>
    `if\nfalse\ntest -n "$ON"\nthen\n:\nelse\n${s}\nfi`,
  exitCondition: (s: string) => `if exit 0; then\n:\nelse\n${s}\nfi`,
  exitBranch: (s: string) => `if true; then\nexit 0\nfi\n${s}`,
  exitGroup: (s: string) => `{ exit 0; }\n${s}`,
  exitEveryBranch: (s: string) =>
    `if [ -n "$ON" ]; then\nexit 0\nelse\nexit 0\nfi\n${s}`,
  exitLoop: (s: string) => `for i in 1; do\nexit 0\ndone\n${s}`,
  exitWhile: (s: string) => `while true; do\nexit 0\ndone\n${s}`,
  broken: (s: string) => `for i in 1; do\nbreak\n${s}\ndone`,
  skippedRest: (s: string) => `for i in 1; do\ncontinue\n${s}\ndone`,
  emptyLoop: (s: string) => `for i in; do\n${s}\ndone`,
  otherWord: (s: string) => `case a in\nb) ${s}\n;;\nesac`,
  shadowed: (s: string) => `case "$ON" in\n*) :\n;;\n1) ${s}\n;;\nesac`,
  shadowedInline: (s: string) => `case "$ON" in *) : ;; 1) ${s}\n;;\nesac`,
  shadowedParen: (s: string) => `case "$ON" in\n(*) :\n;;\n1) ${s}\n;;\nesac`,
  exitNegated: (s: string) => `! {\nexit 0\n}\n${s}`,
  exitInlineGroup: (s: string) => `cd . && { exit 0; }\n${s}`,
  exitInlineCondition: (s: string) => `cd . && if exit 0; then\n:\nfi\n${s}`,
  breakInlineGroup: (s: string) =>
    `for i in 1; do\ncd . && { break; }\n${s}\ndone`,
  ignoredInlineGroup: (s: string) => `cd . && { set +e; }\n${s}\n:`,
  exitAfterAnd: (s: string) => `true && {\nexit 0\n}\n${s}`,
  exitIfAfterAnd: (s: string) => `true && if true; then\nexit 0\nfi\n${s}`,
  exitCase: (s: string) => `case "$ON" in\n*) exit 0 ;;\nesac\n${s}`,
  exitThen: (s: string) => `exit 0 && ${s}`,
  exitSame: (s: string) => `exit 0; ${s}`,
  exitLater: (s: string) => `cd . && exit 0 && ${s}`,
  unequalThen: (s: string) => `[ 1 = 2 ] && ${s}\n:`,
  exitEqual: (s: string) => `if [ 1 = 1 ]; then exit 0; fi\n${s}`,
  breakTwo: (s: string) =>
    `for i in 1; do\nfor j in 1; do\nbreak 2\ndone\n${s}\ndone`,
  continueTwo: (s: string) =>
    `for i in 1; do\nfor j in 1; do\ncontinue 2\ndone\n${s}\ndone`,
  breakVariable: (s: string) =>
    `N=2\nfor i in 1; do\nfor j in 1; do\nbreak "$N"\ndone\n${s}\ndone`,
  breakThree: (s: string) =>
    `for h in 1; do\nfor i in 1; do\nfor j in 1; do\nbreak 3\ndone\ndone\n${s}\ndone`,
  quotedExitThen: (s: string) => `"exit" 0 && ${s}`,
  singleQuotedExit: (s: string) => `'exit' 0; ${s}`,
  escapedExit: (s: string) => `e\\xit 0\n${s}`,
  joinedExit: (s: string) => `ex"it" 0\n${s}`,
  quotedBreak: (s: string) => `for i in 1; do\n'break'\n${s}\ndone`,
  quotedBreakTwo: (s: string) =>
    `for i in 1; do\nfor j in 1; do\n'break' 2\ndone\n${s}\ndone`,
  quotedContinue: (s: string) => `for i in 1; do\n"continue"\n${s}\ndone`,
  quotedExec: (s: string) => `"exec" true\n${s}`,
  wrappedExec: (s: string) => `command exec true\n${s}`,
  quotedWrapper: (s: string) => `"command" exit 0\n${s}`,
  optionWrapper: (s: string) => `command -p exit 0\n${s}`,
  builtinExit: (s: string) => `builtin -- exit 0\n${s}`,
  quotedIgnore: (s: string) => `"set" +e\n${s}\n:`,
  quotedTrap: (s: string) => `'trap' 'exit 0' EXIT\n${s}`,
  evalExit: (s: string) => `eval "exit 0"\n${s}`,
  evalJoined: (s: string) => `eval "e"'xit 0'\n${s}`,
  evalIgnore: (s: string) => `"eval" 'set +e'\n${s}\n:`,
  shortCircuit: (s: string) => `true || ${s}`,
  skippedAnd: (s: string) => `false && ${s}\n:`,
  exited: (s: string) => `exit 0\n${s}`,
  replaced: (s: string) => `exec true\n${s}`,
  uncalled: (s: string) => `unused() {\n${s}\n}`,
  trapped: (s: string) => `trap 'exit 0' EXIT\n${s}`,
  skippedGroup: (s: string) => `false && {\n${s}\n}\n:`,
  skippedSubshell: (s: string) => `true || (\n${s}\n)`,
  skippedLoop: (s: string) => `false && for i in 1; do\n${s}\ndone\n:`,
  negatedGroup: (s: string) => `! {\n${s}\n}`,
  negatedSubshell: (s: string) => `! (\n${s}\n)`,
  groupOr: (s: string) => `{\n${s}\n} || true`,
  subshellOr: (s: string) => `(\n${s}\n) || true`,
  blockOr: (s: string) => `if [ -n "$ON" ]; then\n${s}\nfi || true`,
  loopOr: (s: string) => `for i in 1; do\n${s}\ndone | cat`,
} as const;
type Wrapper = keyof typeof WRAPPERS;
const NAMES = Rec.keys(WRAPPERS) as ReadonlyArray<Wrapper>;
const PLAIN = Arr.take(NAMES, NAMES.indexOf("orTrue"));

const SHELLS = [undefined, "bash", "sh"] as const;
type Shell = (typeof SHELLS)[number];

const failsUnder = (run: string, shell: Shell): boolean => {
  const args = shell === "bash" ? ["-eo", "pipefail"] : ["-e"];
  const { status } = spawnSync(
    "bash",
    ["--noprofile", "--norc", ...args, "-c", `${PRELUDE}${run}`],
    { stdio: "ignore", timeout: 5000 }
  );
  return status !== 0;
};

it.effect(
  "the command floor calls a gate enforced only when bash really fails with it",
  () =>
    Effect.gen(function* () {
      const seen = new Set<Wrapper>();
      const verdicts = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x256_0001,
        runs: 1500,
        gen: (t) => ({
          layers: Arr.makeBy(t.int(1, 4), () => t.pick(NAMES) ?? "same"),
          shell: t.pick(SHELLS),
        }),
        prop: ({ layers, shell }) =>
          Effect.sync(() => {
            const run = Arr.reduce(layers, GATE, (s, name) =>
              WRAPPERS[name](s)
            );
            for (const name of layers) seen.add(name);
            const enforced = commandEnforced({ run, required: GATE, shell });
            verdicts.add(String(enforced));
            if (enforced)
              assert.isTrue(
                failsUnder(run, shell),
                JSON.stringify({ layers, shell, run })
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...NAMES]);
      assert.sameMembers([...verdicts], ["true", "false"]);
    }),
  60_000
);

it.effect(
  "the command floor accepts every plain use of a gate and refuses every neutralized one",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { name: NAMES },
        prop: ({ name }) =>
          Effect.sync(() => {
            const run = WRAPPERS[name](GATE);
            const plain = Arr.contains(PLAIN, name);
            assert.strictEqual(
              commandEnforced({ run, required: GATE, shell: undefined }),
              plain,
              name
            );
            if (plain) assert.isTrue(failsUnder(run, undefined), name);
            assert.isTrue(
              commandEnforced({
                run: `${WRAPPERS.echoed(GATE)}\n${GATE}`,
                required: GATE,
                shell: undefined,
              })
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      for (const run of [
        `exit 0\nelse\n${GATE}`,
        `${GATE}\nfi`,
        `if [ -n "$ON" ]; then\n${GATE}`,
        `${GATE} "`,
        `${GATE})`,
        `(\n${GATE}\n) &`,
        `false && ${GATE}`,
        `! true && ${GATE}`,
        `exit 1 && ${GATE}`,
        `set +e\n(\nset -e\n:\n)\n${GATE}\n:`,
      ])
        assert.isFalse(
          commandEnforced({ run, required: GATE, shell: undefined }),
          run
        );
      const collected = `(\n${GATE}\n) &\nwait "$!"`;
      assert.isTrue(failsUnder(collected, undefined));
      assert.isTrue(
        commandEnforced({ run: collected, required: GATE, shell: undefined })
      );
      const whole = (run: string) =>
        commandEnforced({ run, required: undefined, shell: undefined });
      for (const run of [GATE, `echo a >> "$OUT"`, `echo a\n${GATE}`])
        assert.isTrue(whole(run), run);
      for (const run of [
        "",
        "echo a",
        `${GATE} || true`,
        `echo ${GATE} > /dev/null`,
        `\\echo ${GATE}`,
        `"echo" ${GATE}`,
      ])
        assert.isFalse(whole(run), run);
      const piped = `${GATE} | cat`;
      for (const shell of SHELLS)
        assert.strictEqual(
          commandEnforced({ run: piped, required: GATE, shell }),
          shell === "bash"
        );
    }),
  30_000
);
