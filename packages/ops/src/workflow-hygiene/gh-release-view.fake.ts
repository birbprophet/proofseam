import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { makeWorkflow, rulesOf } from "./support.fake.ts";

const GH_CASES = {
  safeKcheckPattern: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO" --json isDraft,assets 2>"$err_file")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  echo "exists"
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'; then
  echo "::error::Failed to confirm HTTP 404" >&2
  exit 1
fi`,
    bad: false,
  },
  safeNeZeroBranch: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -ne 0 ]; then
  api_rc=0
  gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
  if [ "$api_rc" -eq 0 ] || ! grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)' "$api_out"; then
    exit 1
  fi
fi`,
    bad: false,
  },
  safeArithNeZero: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if (( view_rc != 0 )); then
  api_resp="$(gh api -i "repos/\${REPO}/releases/tags/\${TAG}" 2>&1)" || true
  if ! printf '%s\\n' "$api_resp" | grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'; then
    exit 1
  fi
fi`,
    bad: false,
  },
  safePositive404WithElseExit: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -ne 0 ]; then
  api_resp="$(gh api -i "repos/\${REPO}/releases/tags/\${TAG}" 2>&1)" || true
  if printf '%s\\n' "$api_resp" | grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'; then
    echo "confirmed missing"
  else
    exit 1
  fi
fi`,
    bad: false,
  },
  safeNonSpaceVersion404: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[^ ]+ 404([[:space:]]|$)'; then
  exit 1
fi`,
    bad: false,
  },
  safeExactStatusEq404: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_code="$(awk 'NR == 1 { print $2 }' "$api_out")"
if [ "$api_rc" -eq 0 ] || [ "$status_code" != "404" ]; then
  exit 1
fi`,
    bad: false,
  },
  safePureAssignWithErrexit: {
    script: `set -euo pipefail
release_meta="$(gh release view "$TAG" --repo "$REPO")"`,
    bad: false,
  },
  safeBareWithErrexit: {
    script: `set -euo pipefail
gh release view "$TAG" --repo "$REPO"`,
    bad: false,
  },
  status500With404Echo: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 500([[:space:]]|$)'; then
  echo "::error::Failed to confirm HTTP 404 status=\${status_line}" >&2
  exit 1
fi`,
    bad: true,
  },
  statusAlternation404Or500: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ (404|500)([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusCharClass400Or404: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 40[04]([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusCharClass4500Or404: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ [45]0[04]([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusWildcardDot: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 40.([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusOptionalDigit: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 404?([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusTopLevelAlternation: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)|^HTTP/[0-9.]+ 500([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusMissingTrailingBoundary: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 404'; then
  exit 1
fi`,
    bad: true,
  },
  statusMultiPatternGrep: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq -e '^HTTP/[0-9.]+ 404([[:space:]]|$)' -e '^HTTP/[0-9.]+ 500([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusWildcardVersion: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/.* 404([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusMissingStartAnchor: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq 'HTTP/[0-9.]+ 404([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusUnanchoredExact404: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '404'; then
  exit 1
fi`,
    bad: true,
  },
  statusBashRegexAlternation: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! [[ "$status_line" =~ ^HTTP/[0-9.]+[[:space:]]+(404|500)([[:space:]]|$) ]]; then
  exit 1
fi`,
    bad: true,
  },
  non404WarnNoExit: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  if [ "$bad" = "1" ]; then
    exit 1
  fi
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'; then
  echo warning
fi`,
    bad: true,
  },
  unnegated404Check: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  positive404WithoutElse: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -ne 0 ]; then
  api_resp="$(gh api -i "repos/\${REPO}/releases/tags/\${TAG}" 2>&1)" || true
  if printf '%s\\n' "$api_resp" | grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'; then
    echo "missing"
  fi
fi`,
    bad: true,
  },
  missingApiProbe: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
if ! grep -Eq 'HTTP/2 404' "$err_file"; then
  exit 1
fi`,
    bad: true,
  },
  missing404Check: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" || true
exit 1`,
    bad: true,
  },
  missingNonZeroExit: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" || true
grep -Eq '^HTTP/[0-9.]+ 404' "$api_out" || echo "warn"`,
    bad: true,
  },
  missingRcVarCheck: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" || true
if ! grep -Eq '^HTTP/[0-9.]+ 404' "$api_out"; then
  exit 1
fi`,
    bad: true,
  },
  decoy404BeforeView: {
    script: `set -euo pipefail
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" || true
grep -Eq '^HTTP/[0-9.]+ 404' "$api_out" || exit 1
echo "$view_rc"
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
echo "continuing"`,
    bad: true,
  },
  pipeCatOrTrue: {
    script: `gh release view v1 | cat || true`,
    bad: true,
  },
  pipefailCatOrTrue: {
    script: `set -euo pipefail
gh release view v1 | cat || true`,
    bad: true,
  },
  pipeNoPipefail: {
    script: `gh release view v1 | cat`,
    bad: true,
  },
  echoSubSuppression: {
    script: `set -euo pipefail
echo "$(gh release view v1)"`,
    bad: true,
  },
  localSubSuppression: {
    script: `set -euo pipefail
local meta="$(gh release view v1)"`,
    bad: true,
  },
  unquotedHeredocReleaseView: {
    script: `cat <<EOF
$(gh release view v1)
EOF`,
    bad: true,
  },
  orTrue: {
    script: `gh release view "$TAG" --repo "$REPO" || true`,
    bad: true,
  },
  orEcho: {
    script: `gh release view "$TAG" --repo "$REPO" || echo "missing"`,
    bad: true,
  },
  orCreate: {
    script: `gh release view "$TAG" --repo "$REPO" || gh release create "$TAG"`,
    bad: true,
  },
  subOrTrue: {
    script: `release_meta="$(gh release view "$TAG" --repo "$REPO")" || true`,
    bad: true,
  },
  innerSubOrTrue: {
    script: `release_meta="$(gh release view "$TAG" --repo "$REPO" || true)"`,
    bad: true,
  },
  ifCheck: {
    script: `if gh release view "$TAG" --repo "$REPO" >/dev/null 2>&1; then
  echo "exists"
else
  gh release create "$TAG"
fi`,
    bad: true,
  },
  ifNegated: {
    script: `if ! gh release view "$TAG" --repo "$REPO"; then
  gh release create "$TAG"
fi`,
    bad: true,
  },
  whileCheck: {
    script: `while gh release view "$TAG" --repo "$REPO"; do
  sleep 1
done`,
    bad: true,
  },
  andChain: {
    script: `gh release view "$TAG" --repo "$REPO" && echo "exists"`,
    bad: true,
  },
  bareWithPlusE: {
    script: `set +e
gh release view "$TAG" --repo "$REPO"
echo "continued"`,
    bad: true,
  },
  bareSubOrAssignOther: {
    script: `release_meta="$(gh release view "$TAG" --repo "$REPO")" || missing=1`,
    bad: true,
  },
  heredocDoc: {
    script: `cat <<'EOF'
gh release view v1.0.0 || true
EOF`,
    bad: false,
  },
} as const;

export const testGhReleaseView = () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: { caseKey: Rec.keys(GH_CASES) },
      prop: ({ caseKey }) =>
        Effect.sync(() => {
          const sample = GH_CASES[caseKey];
          const rules = rulesOf(
            makeWorkflow({
              jobYaml: "runs-on: ubuntu-latest",
              script: sample.script,
            })
          );
          assert.strictEqual(
            Arr.contains(rules, "fail-closed-gh-release-view"),
            sample.bad,
            `case=${caseKey} rules=${Arr.join(rules, ",")}`
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });
