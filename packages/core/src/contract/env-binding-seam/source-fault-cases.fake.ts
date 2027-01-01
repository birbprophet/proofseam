import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { baseValidSources } from "./fixtures.fake.ts";

export const SOURCE_FAULTS = [
  "valid",
  "missingSource",
  "conflictingSource",
  "oversizedSource",
  "malformedUtf16Source",
  "nulSource",
  "missingSymbol",
  "commentOnlyLine",
  "commentOnlyBlock",
  "stringOnlySymbol",
  "templateOnlySymbol",
  "substringOnlySymbol",
  "shellUnset",
  "shellUnsetFlag",
  "shellUnsetFuncFlag",
  "shellUnsetMixedFlags",
  "shellUnsetDynamicBeforeDash",
  "shellUnsetFuncAfterDoubleDashDynamic",
  "shellUnsetDoubleDash",
  "shellUnsetQuoted",
  "shellUnsetSingleQuoted",
  "shellUnsetContinuation",
  "shellUnsetSplitWord",
  "shellUnsetDynamic",
  "shellUnsetAfterPrefix",
  "shellUnsetAfterSep",
  "shellUnsetAfterIf",
  "shellUnsetAfterThen",
  "shellUnsetAfterElif",
  "shellUnsetAfterElse",
  "shellUnsetAfterWhile",
  "shellUnsetAfterDo",
  "shellUnsetAfterUntil",
  "shellUnsetAfterBang",
  "shellUnsetAfterTime",
  "shellUnsetAfterTimeFlag",
  "shellUnsetAfterThenPrefix",
  "shellExecClearEnv",
  "shellExecClearEnvBundled",
  "shellExecClearEnvWithArg",
  "shellExecClearEnvArgvFlag",
  "shellExecArgvNamedC",
  "shellExecArgvCompactC",
  "shellExecClearEnvWithEnvResupply",
  "shellExecClearEnvWithEnvPartial",
  "shellEnvUnset",
  "shellEnvUnsetEquals",
  "shellEnvUnsetLong",
  "shellEnvUnsetCompact",
  "shellEnvUnsetDynamic",
  "shellEnvIgnore",
  "shellEnvIgnoreLong",
  "shellEnvIgnoreDash",
  "shellEnvIgnorePartialResupply",
  "shellEnvIgnoreFullResupply",
  "shellEnvIgnoreQuotedFullResupply",
  "shellEnvIgnoreSingleQuotedResupply",
  "shellEnvIgnoreQuotedPartialResupply",
  "shellEnvSplitString",
  "shellEvalUnset",
  "shellCmdSubstUnset",
  "shellCommentedUnset",
  "shellEchoUnset",
  "shellPrintfUnset",
  "missingWrapperSource",
] as const;

type SourceFault = (typeof SOURCE_FAULTS)[number];

export const buildSourceFaultSources = (
  fault: SourceFault
): Array<C.EnvBindingSource> => {
  let sources: Array<C.EnvBindingSource> = [...baseValidSources()];
  const replace = (file: string, content: string | null) => {
    sources = Arr.map(sources, (s) =>
      s.path === file ? { path: file, content } : s
    );
  };
  switch (fault) {
    case "valid":
      break;
    case "missingSource":
      replace("src/worker.ts", null);
      break;
    case "conflictingSource":
      sources.push({
        path: "src/worker.ts",
        content: "export const other = 1;\n",
      });
      break;
    case "oversizedSource":
      replace(
        "src/worker.ts",
        Str.repeat(C.MAX_ENV_BINDING_SOURCE_CHARS + 1)("a")
      );
      break;
    case "malformedUtf16Source":
      replace("src/worker.ts", "export const API_ORIGIN = '\ud800';");
      break;
    case "nulSource":
      replace("src/worker.ts", "export const API_ORIGIN = 1;\0");
      break;
    case "missingSymbol":
      replace(
        "src/worker.ts",
        "export const x = [ENABLE_HEDGING, SIGNING_KEY, SHADOW_SECRET];"
      );
      break;
    case "commentOnlyLine":
      replace(
        "src/worker.ts",
        "// API_ORIGIN\nexport const x = [ENABLE_HEDGING, SIGNING_KEY, SHADOW_SECRET];"
      );
      break;
    case "commentOnlyBlock":
      replace(
        "src/worker.ts",
        "/* API_ORIGIN */\nexport const x = [ENABLE_HEDGING, SIGNING_KEY, SHADOW_SECRET];"
      );
      break;
    case "stringOnlySymbol":
      replace(
        "src/worker.ts",
        'export const x = ["API_ORIGIN", ENABLE_HEDGING, SIGNING_KEY, SHADOW_SECRET];'
      );
      break;
    case "templateOnlySymbol":
      replace(
        "src/worker.ts",
        "export const x = [`API_ORIGIN`, ENABLE_HEDGING, SIGNING_KEY, SHADOW_SECRET];"
      );
      break;
    case "substringOnlySymbol":
      replace(
        "src/worker.ts",
        "export const x = [API_ORIGIN_V2, ENABLE_HEDGING, SIGNING_KEY, SHADOW_SECRET];"
      );
      break;
    case "shellUnset":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nunset ENABLE_HEDGING\n"
      );
      break;
    case "shellUnsetFlag":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nunset -v SIGNING_KEY\n"
      );
      break;
    case "shellUnsetFuncFlag":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nunset -f API_ORIGIN\n"
      );
      break;
    case "shellUnsetMixedFlags":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nunset -fv API_ORIGIN\n"
      );
      break;
    case "shellUnsetDynamicBeforeDash":
      replace(
        "scripts/deploy.sh",
        '#!/usr/bin/env bash\nunset -f "$TARGET" API_ORIGIN\n'
      );
      break;
    case "shellUnsetFuncAfterDoubleDashDynamic":
      replace(
        "scripts/deploy.sh",
        '#!/usr/bin/env bash\nunset -f -- "$TARGET"\n'
      );
      break;
    case "shellUnsetDoubleDash":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nunset -- ENABLE_HEDGING\n"
      );
      break;
    case "shellUnsetQuoted":
      replace(
        "scripts/deploy.sh",
        '#!/usr/bin/env bash\nunset "ENABLE_HEDGING"\n'
      );
      break;
    case "shellUnsetSingleQuoted":
      replace("scripts/deploy.sh", "#!/usr/bin/env bash\nunset 'API_ORIGIN'\n");
      break;
    case "shellUnsetContinuation":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nunset \\\n  ENABLE_HEDGING\n"
      );
      break;
    case "shellUnsetSplitWord":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nunset ENABLE_\\\nHEDGING\n"
      );
      break;
    case "shellUnsetDynamic":
      replace("scripts/deploy.sh", '#!/usr/bin/env bash\nunset "${TARGET}"\n');
      break;
    case "shellUnsetAfterPrefix":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nFOO=bar unset ENABLE_HEDGING\n"
      );
      break;
    case "shellUnsetAfterSep":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\necho ok && unset ENABLE_HEDGING\n"
      );
      break;
    case "shellUnsetAfterIf":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nif unset ENABLE_HEDGING; then echo ok; fi\n"
      );
      break;
    case "shellUnsetAfterThen":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nif true; then unset ENABLE_HEDGING; fi\n"
      );
      break;
    case "shellUnsetAfterElif":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nif false; then echo a; elif unset ENABLE_HEDGING; then echo b; fi\n"
      );
      break;
    case "shellUnsetAfterElse":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nif false; then echo a; else unset ENABLE_HEDGING; fi\n"
      );
      break;
    case "shellUnsetAfterWhile":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nwhile unset ENABLE_HEDGING; do echo ok; done\n"
      );
      break;
    case "shellUnsetAfterDo":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nwhile true; do unset ENABLE_HEDGING; done\n"
      );
      break;
    case "shellUnsetAfterUntil":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nuntil unset ENABLE_HEDGING; do echo ok; done\n"
      );
      break;
    case "shellUnsetAfterBang":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\n! unset ENABLE_HEDGING\n"
      );
      break;
    case "shellUnsetAfterTime":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\ntime unset ENABLE_HEDGING\n"
      );
      break;
    case "shellUnsetAfterTimeFlag":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\ntime -p unset ENABLE_HEDGING\n"
      );
      break;
    case "shellUnsetAfterThenPrefix":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nif true; then FOO=1 unset ENABLE_HEDGING; fi\n"
      );
      break;
    case "shellExecClearEnv":
      replace("scripts/deploy.sh", "#!/usr/bin/env bash\nexec -c deploy\n");
      break;
    case "shellExecClearEnvBundled":
      replace("scripts/deploy.sh", "#!/usr/bin/env bash\nexec -cl deploy\n");
      break;
    case "shellExecClearEnvWithArg":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nexec -c -a custom deploy\n"
      );
      break;
    case "shellExecClearEnvArgvFlag":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nexec -ca custom deploy\n"
      );
      break;
    case "shellExecArgvNamedC":
      replace("scripts/deploy.sh", "#!/usr/bin/env bash\nexec -a c deploy\n");
      break;
    case "shellExecArgvCompactC":
      replace("scripts/deploy.sh", "#!/usr/bin/env bash\nexec -ac deploy\n");
      break;
    case "shellExecClearEnvWithEnvResupply":
      replace(
        "scripts/deploy.sh",
        '#!/usr/bin/env bash\nexec -c env "API_ORIGIN=$API_ORIGIN" "ENABLE_HEDGING=$ENABLE_HEDGING" "SIGNING_KEY=$SIGNING_KEY" "SHADOW_SECRET=$SHADOW_SECRET" deploy\n'
      );
      break;
    case "shellExecClearEnvWithEnvPartial":
      replace(
        "scripts/deploy.sh",
        '#!/usr/bin/env bash\nexec -c env API_ORIGIN="$API_ORIGIN" deploy\n'
      );
      break;
    case "shellEnvUnset":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nenv -u API_ORIGIN deploy\n"
      );
      break;
    case "shellEnvUnsetEquals":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nenv --unset=API_ORIGIN deploy\n"
      );
      break;
    case "shellEnvUnsetLong":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nenv --unset API_ORIGIN deploy\n"
      );
      break;
    case "shellEnvUnsetCompact":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nenv -uAPI_ORIGIN deploy\n"
      );
      break;
    case "shellEnvUnsetDynamic":
      replace(
        "scripts/deploy.sh",
        '#!/usr/bin/env bash\nenv -u "$TARGET" deploy\n'
      );
      break;
    case "shellEnvIgnore":
      replace("scripts/deploy.sh", "#!/usr/bin/env bash\nenv -i deploy\n");
      break;
    case "shellEnvIgnoreLong":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nenv --ignore-environment deploy\n"
      );
      break;
    case "shellEnvIgnoreDash":
      replace("scripts/deploy.sh", "#!/usr/bin/env bash\nenv - deploy\n");
      break;
    case "shellEnvIgnorePartialResupply":
      replace(
        "scripts/deploy.sh",
        '#!/usr/bin/env bash\nenv -i API_ORIGIN="$API_ORIGIN" deploy\n'
      );
      break;
    case "shellEnvIgnoreFullResupply":
      replace(
        "scripts/deploy.sh",
        '#!/usr/bin/env bash\nenv -i API_ORIGIN="$API_ORIGIN" ENABLE_HEDGING="$ENABLE_HEDGING" SIGNING_KEY="$SIGNING_KEY" SHADOW_SECRET="$SHADOW_SECRET" deploy\n'
      );
      break;
    case "shellEnvIgnoreQuotedFullResupply":
      replace(
        "scripts/deploy.sh",
        '#!/usr/bin/env bash\nenv -i "API_ORIGIN=$API_ORIGIN" "ENABLE_HEDGING=$ENABLE_HEDGING" "SIGNING_KEY=$SIGNING_KEY" "SHADOW_SECRET=$SHADOW_SECRET" deploy\n'
      );
      break;
    case "shellEnvIgnoreSingleQuotedResupply":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\nenv -i 'API_ORIGIN=1' 'ENABLE_HEDGING=1' 'SIGNING_KEY=1' 'SHADOW_SECRET=1' deploy\n"
      );
      break;
    case "shellEnvIgnoreQuotedPartialResupply":
      replace(
        "scripts/deploy.sh",
        '#!/usr/bin/env bash\nenv -i "API_ORIGIN=$API_ORIGIN" deploy\n'
      );
      break;
    case "shellEnvSplitString":
      replace("scripts/deploy.sh", '#!/usr/bin/env bash\nenv -S "deploy"\n');
      break;
    case "shellEvalUnset":
      replace(
        "scripts/deploy.sh",
        '#!/usr/bin/env bash\neval "unset API_ORIGIN"\n'
      );
      break;
    case "shellCmdSubstUnset":
      replace(
        "scripts/deploy.sh",
        '#!/usr/bin/env bash\nout="$(unset ENABLE_HEDGING)"\n'
      );
      break;
    case "shellCommentedUnset":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\n# unset ENABLE_HEDGING\necho ok\n"
      );
      break;
    case "shellEchoUnset":
      replace(
        "scripts/deploy.sh",
        "#!/usr/bin/env bash\necho unset ENABLE_HEDGING\n"
      );
      break;
    case "shellPrintfUnset":
      replace(
        "scripts/deploy.sh",
        '#!/usr/bin/env bash\nprintf "unset %s" ENABLE_HEDGING\n'
      );
      break;
    case "missingWrapperSource":
      replace("scripts/deploy.sh", null);
      break;
  }
  return sources;
};
