import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as Str from "effect/String";

import type {
  ArchSeamFinding,
  CapabilityIsolationSeamDecl,
  CapabilityRuntimeProbeResult,
  ForbiddenCapability,
} from "../schema.ts";
import {
  capabilityAstOps,
  isRec,
  staticStringLiteral,
  TS_PARSE_OPTS,
} from "./ast.ts";
import {
  CAPABILITY_GLOBAL_MAP,
  CAPABILITY_MEMBER_MAP,
  capabilityOps,
  GLOBAL_ROOTS,
  WEBGL_CONTEXTS,
} from "./capabilities.ts";

const { collectPatternBindings, propertyName, resolveRelativeModule } =
  capabilityAstOps;
const { matchForbiddenImport } = capabilityOps;

export const evaluateCapabilityIsolationSeam = (input: {
  readonly decl: CapabilityIsolationSeamDecl;
  readonly sourceMap: ReadonlyMap<string, string | null>;
  readonly runtimeProbes: ReadonlyArray<CapabilityRuntimeProbeResult>;
}): ReadonlyArray<ArchSeamFinding> => {
  const { decl, sourceMap } = input;
  const findings: Array<ArchSeamFinding> = [];
  const push = (
    code: ArchSeamFinding["code"],
    message: string,
    target?: string
  ) =>
    findings.push({
      code,
      seamKind: "capability-isolation",
      seamName: decl.name,
      ...(target === undefined ? {} : { target }),
      message,
    });

  const forbidSet = new Set<ForbiddenCapability>(decl.forbid);
  const forbiddenGlobals = new Map<string, ForbiddenCapability>();
  const forbiddenMembers = new Map<string, ForbiddenCapability>();
  for (const cap of forbidSet) {
    for (const g of CAPABILITY_GLOBAL_MAP[cap]) forbiddenGlobals.set(g, cap);
    for (const [obj, prop] of CAPABILITY_MEMBER_MAP[cap])
      forbiddenMembers.set(`${obj}.${prop}`, cap);
  }
  const allowImports =
    decl.allow_imports === undefined ? undefined : new Set(decl.allow_imports);

  const queue: Array<string> = [decl.entry, ...(decl.modules ?? [])];
  const visited = new Set<string>();

  for (let file = queue.shift(); file !== undefined; file = queue.shift()) {
    if (visited.has(file)) continue;
    visited.add(file);
    const src = sourceMap.get(file);
    if (src === undefined || src === null) {
      push("missing-source", `Missing module source: ${file}`, file);
      continue;
    }
    const parsed = R.try({
      try: () => parse(src, TS_PARSE_OPTS),
      catch: (e) => (e instanceof Error ? e.message : String(e)),
    });
    if (R.isFailure(parsed)) {
      push(
        "capability-parse-error",
        `Unable to parse module ${file}: ${parsed.failure}`,
        file
      );
      continue;
    }

    const checkImportSpecifier = (spec: string, isTypeOnly: boolean): void => {
      if (isTypeOnly) return;
      const cap = matchForbiddenImport(spec, forbidSet);
      if (cap !== undefined) {
        push(
          "forbidden-capability-import",
          `Module ${file} imports '${spec}' which requires forbidden capability '${cap}'`,
          file
        );
        return;
      }
      const resolvedLocal = resolveRelativeModule(file, spec, sourceMap);
      if (resolvedLocal !== undefined) {
        if (!visited.has(resolvedLocal)) queue.push(resolvedLocal);
        return;
      }
      if (
        allowImports !== undefined &&
        !Str.startsWith("./")(spec) &&
        !Str.startsWith("../")(spec) &&
        !allowImports.has(spec)
      ) {
        push(
          "forbidden-capability-import",
          `Module ${file} imports '${spec}' outside allow_imports`,
          file
        );
      }
    };

    const topScope = new Set<string>();
    const programBody: ReadonlyArray<unknown> = parsed.success.program.body;
    for (const stmt of programBody) {
      if (!isRec(stmt)) continue;
      if (stmt["type"] === "ImportDeclaration") {
        const spec = isRec(stmt["source"])
          ? stmt["source"]["value"]
          : undefined;
        if (typeof spec === "string") {
          checkImportSpecifier(spec, stmt["importKind"] === "type");
        }
        if (Arr.isArray(stmt["specifiers"])) {
          for (const sp of stmt["specifiers"]) {
            if (
              isRec(sp) &&
              isRec(sp["local"]) &&
              typeof sp["local"]["name"] === "string"
            )
              topScope.add(sp["local"]["name"]);
          }
        }
      } else if (
        stmt["type"] === "ExportNamedDeclaration" ||
        stmt["type"] === "ExportAllDeclaration"
      ) {
        const spec = isRec(stmt["source"])
          ? stmt["source"]["value"]
          : undefined;
        if (typeof spec === "string") {
          checkImportSpecifier(spec, stmt["exportKind"] === "type");
        }
      }
      const declNode: unknown =
        stmt["type"] === "ExportNamedDeclaration" ||
        stmt["type"] === "ExportDefaultDeclaration"
          ? stmt["declaration"]
          : stmt;
      if (isRec(declNode)) {
        if (
          (declNode["type"] === "FunctionDeclaration" ||
            declNode["type"] === "ClassDeclaration") &&
          isRec(declNode["id"]) &&
          typeof declNode["id"]["name"] === "string"
        ) {
          topScope.add(declNode["id"]["name"]);
        } else if (
          declNode["type"] === "VariableDeclaration" &&
          Arr.isArray(declNode["declarations"])
        ) {
          for (const d of declNode["declarations"])
            if (isRec(d)) collectPatternBindings(d["id"], topScope);
        }
      }
    }

    const walk = (
      node: unknown,
      scope: ReadonlySet<string>,
      parentType: string,
      parentKey: string
    ): void => {
      if (Arr.isArray(node)) {
        for (const item of node) walk(item, scope, parentType, parentKey);
        return;
      }
      if (!isRec(node)) return;
      const t = typeof node["type"] === "string" ? node["type"] : "";
      if (Str.startsWith("TS")(t)) return;

      if (t === "ImportExpression") {
        const lit = staticStringLiteral(node["source"]);
        if (lit === undefined) {
          push(
            "dynamic-capability-import",
            `Module ${file} uses dynamic import() with non-literal specifier`,
            file
          );
        } else {
          checkImportSpecifier(lit, false);
        }
      }

      if (t === "CallExpression") {
        const callee = node["callee"];
        const args = Arr.isArray(node["arguments"]) ? node["arguments"] : [];
        if (isRec(callee) && callee["type"] === "Import") {
          const lit = staticStringLiteral(args[0]);
          if (lit === undefined) {
            push(
              "dynamic-capability-import",
              `Module ${file} uses dynamic import() with non-literal specifier`,
              file
            );
          } else {
            checkImportSpecifier(lit, false);
          }
        } else if (
          isRec(callee) &&
          callee["type"] === "Identifier" &&
          callee["name"] === "require" &&
          !scope.has("require")
        ) {
          const lit = staticStringLiteral(args[0]);
          if (lit === undefined) {
            push(
              "dynamic-capability-import",
              `Module ${file} uses dynamic require() with non-literal specifier`,
              file
            );
          } else {
            checkImportSpecifier(lit, false);
          }
        } else if (
          isRec(callee) &&
          callee["type"] === "Identifier" &&
          callee["name"] === "eval" &&
          !scope.has("eval")
        ) {
          push(
            "dynamic-capability-import",
            `Module ${file} calls eval() which bypasses capability isolation`,
            file
          );
        } else if (
          isRec(callee) &&
          callee["type"] === "MemberExpression" &&
          isRec(callee["object"]) &&
          callee["object"]["type"] === "Identifier" &&
          callee["object"]["name"] === "process" &&
          propertyName(callee["property"], callee["computed"] === true) ===
            "getBuiltinModule"
        ) {
          const lit = staticStringLiteral(args[0]);
          if (lit === undefined) {
            push(
              "dynamic-capability-import",
              `Module ${file} calls process.getBuiltinModule() with non-literal specifier`,
              file
            );
          } else {
            checkImportSpecifier(lit, false);
          }
        } else if (
          forbidSet.has("webgl") &&
          isRec(callee) &&
          callee["type"] === "MemberExpression" &&
          propertyName(callee["property"], callee["computed"] === true) ===
            "getContext"
        ) {
          const ctxArg = staticStringLiteral(args[0]);
          if (ctxArg !== undefined && WEBGL_CONTEXTS.has(ctxArg)) {
            push(
              "forbidden-capability-global",
              `Module ${file} requests WebGL/WebGPU context '${ctxArg}'`,
              file
            );
          }
        }
      }

      if (
        t === "NewExpression" &&
        isRec(node["callee"]) &&
        node["callee"]["type"] === "Identifier" &&
        node["callee"]["name"] === "Function" &&
        !scope.has("Function")
      ) {
        push(
          "dynamic-capability-import",
          `Module ${file} constructs dynamic Function() which bypasses capability isolation`,
          file
        );
      }

      if (t === "MemberExpression") {
        const obj = node["object"];
        const prop = propertyName(node["property"], node["computed"] === true);
        if (
          isRec(obj) &&
          obj["type"] === "Identifier" &&
          typeof obj["name"] === "string" &&
          prop !== undefined
        ) {
          if (GLOBAL_ROOTS.has(obj["name"])) {
            const cap = forbiddenGlobals.get(prop);
            if (cap !== undefined) {
              push(
                "forbidden-capability-global",
                `Module ${file} accesses ${obj["name"]}.${prop} (forbidden capability '${cap}')`,
                file
              );
            }
          } else if (!scope.has(obj["name"])) {
            const mCap = forbiddenMembers.get(`${obj["name"]}.${prop}`);
            if (mCap !== undefined) {
              push(
                "forbidden-capability-global",
                `Module ${file} accesses ${obj["name"]}.${prop} (forbidden capability '${mCap}')`,
                file
              );
            }
          }
        }
      }

      if (t === "Identifier" && typeof node["name"] === "string") {
        const isBindingSite =
          parentKey === "id" ||
          parentKey === "params" ||
          parentKey === "param" ||
          parentKey === "local" ||
          parentKey === "imported" ||
          parentKey === "exported" ||
          (parentType === "MemberExpression" && parentKey === "property") ||
          (parentType === "ObjectProperty" && parentKey === "key") ||
          (parentType === "ObjectMethod" && parentKey === "key") ||
          (parentType === "ClassMethod" && parentKey === "key") ||
          (parentType === "ClassProperty" && parentKey === "key");
        if (!isBindingSite && !scope.has(node["name"])) {
          const cap = forbiddenGlobals.get(node["name"]);
          if (cap !== undefined) {
            push(
              "forbidden-capability-global",
              `Module ${file} references forbidden capability global '${node["name"]}' (${cap})`,
              file
            );
          }
        }
      }

      let nextScope = scope;
      if (
        t === "FunctionDeclaration" ||
        t === "FunctionExpression" ||
        t === "ArrowFunctionExpression" ||
        t === "ObjectMethod" ||
        t === "ClassMethod"
      ) {
        const child = new Set(scope);
        if (isRec(node["id"]) && typeof node["id"]["name"] === "string")
          child.add(node["id"]["name"]);
        if (Arr.isArray(node["params"])) {
          for (const p of node["params"]) collectPatternBindings(p, child);
        }
        nextScope = child;
      } else if (t === "BlockStatement") {
        const child = new Set(scope);
        if (Arr.isArray(node["body"])) {
          for (const st of node["body"]) {
            if (!isRec(st)) continue;
            if (
              st["type"] === "VariableDeclaration" &&
              Arr.isArray(st["declarations"])
            ) {
              for (const d of st["declarations"])
                if (isRec(d)) collectPatternBindings(d["id"], child);
            } else if (
              st["type"] === "FunctionDeclaration" &&
              isRec(st["id"]) &&
              typeof st["id"]["name"] === "string"
            ) {
              child.add(st["id"]["name"]);
            }
          }
        }
        nextScope = child;
      } else if (t === "CatchClause" && node["param"] !== undefined) {
        const child = new Set(scope);
        collectPatternBindings(node["param"], child);
        nextScope = child;
      }

      for (const key of Rec.keys(node)) {
        if (
          key === "loc" ||
          key === "start" ||
          key === "end" ||
          key === "type" ||
          key === "extra" ||
          key === "leadingComments" ||
          key === "trailingComments" ||
          key === "innerComments"
        )
          continue;
        if (
          t === "MemberExpression" &&
          key === "property" &&
          node["computed"] !== true
        )
          continue;
        if (
          t === "ObjectProperty" &&
          key === "key" &&
          node["computed"] !== true
        )
          continue;
        walk(node[key], nextScope, t, key);
      }
    };

    walk(parsed.success.program, topScope, "File", "program");
  }

  const probe = Arr.findFirst(
    input.runtimeProbes,
    (p) => p.seamName === decl.name
  );
  if (probe._tag === "None") {
    if (decl.require_runtime_probe === true) {
      push(
        "runtime-probe-missing",
        `Capability-isolation seam '${decl.name}' requires a runtime probe witness`,
        decl.entry
      );
    }
  } else {
    const p = probe.value;
    if (!p.ok || p.blockedCapabilities.length > 0) {
      const caps = Arr.join(p.blockedCapabilities, ", ");
      push(
        "runtime-probe-failed",
        p.error ??
          `Runtime capability-isolation probe failed for ${decl.entry} (blocked: ${caps})`,
        decl.entry
      );
    }
  }

  return findings;
};
