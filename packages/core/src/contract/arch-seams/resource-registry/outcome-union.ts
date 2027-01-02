import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";

import {
  type ArchSeamFinding,
  type OutcomeUnionDecl,
  sortStrings,
} from "../schema.ts";
import { isRec, keyNameOf, staticString, TS_PARSE_OPTS } from "./ast.ts";

const extractUnionVariantsFromAst = (
  source: string,
  unionName: string,
  discriminant: string
): R.Result<ReadonlyArray<string>, string> => {
  const parsed = R.try({
    try: () => parse(source, TS_PARSE_OPTS),
    catch: (e) => (e instanceof Error ? e.message : String(e)),
  });
  if (R.isFailure(parsed)) return R.fail(parsed.failure);
  const variants: Array<string> = [];
  let found = 0;

  const extractMemberLit = (member: unknown): string | undefined => {
    if (!isRec(member)) return undefined;
    if (
      member["type"] === "TSLiteralType" &&
      isRec(member["literal"]) &&
      member["literal"]["type"] === "StringLiteral" &&
      typeof member["literal"]["value"] === "string"
    ) {
      return member["literal"]["value"];
    }
    if (member["type"] === "TSTypeLiteral" && Arr.isArray(member["members"])) {
      for (const prop of member["members"]) {
        if (!isRec(prop) || prop["type"] !== "TSPropertySignature") continue;
        const propName = keyNameOf(prop["key"]);
        if (propName !== discriminant) continue;
        const ann = isRec(prop["typeAnnotation"])
          ? prop["typeAnnotation"]["typeAnnotation"]
          : undefined;
        if (
          isRec(ann) &&
          ann["type"] === "TSLiteralType" &&
          isRec(ann["literal"]) &&
          ann["literal"]["type"] === "StringLiteral" &&
          typeof ann["literal"]["value"] === "string"
        ) {
          return ann["literal"]["value"];
        }
      }
    }
    return undefined;
  };

  const programBody: ReadonlyArray<unknown> = parsed.success.program.body;
  for (const stmt of programBody) {
    if (!isRec(stmt)) continue;
    const decl: unknown =
      stmt["type"] === "ExportNamedDeclaration" ? stmt["declaration"] : stmt;
    if (!isRec(decl)) continue;
    if (
      decl["type"] === "TSTypeAliasDeclaration" &&
      isRec(decl["id"]) &&
      decl["id"]["name"] === unionName
    ) {
      found += 1;
      const ann = decl["typeAnnotation"];
      if (
        isRec(ann) &&
        ann["type"] === "TSUnionType" &&
        Arr.isArray(ann["types"])
      ) {
        for (const branch of ann["types"]) {
          const lit = extractMemberLit(branch);
          if (lit === undefined)
            return R.fail(
              `Union '${unionName}' contains a branch without literal discriminant '${discriminant}'`
            );
          variants.push(lit);
        }
      } else {
        const single = extractMemberLit(ann);
        if (single === undefined)
          return R.fail(
            `Type '${unionName}' is not a discriminated or string-literal union`
          );
        variants.push(single);
      }
    } else if (
      decl["type"] === "TSEnumDeclaration" &&
      isRec(decl["id"]) &&
      decl["id"]["name"] === unionName &&
      isRec(decl["body"]) &&
      Arr.isArray(decl["body"]["members"])
    ) {
      found += 1;
      for (const m of decl["body"]["members"]) {
        if (!isRec(m)) continue;
        const init = m["initializer"];
        if (
          isRec(init) &&
          init["type"] === "StringLiteral" &&
          typeof init["value"] === "string"
        ) {
          variants.push(init["value"]);
        } else if (isRec(m["id"]) && typeof m["id"]["name"] === "string") {
          variants.push(m["id"]["name"]);
        }
      }
    } else if (
      decl["type"] === "VariableDeclaration" &&
      Arr.isArray(decl["declarations"])
    ) {
      for (const d of decl["declarations"]) {
        if (
          !isRec(d) ||
          !isRec(d["id"]) ||
          d["id"]["name"] !== unionName ||
          !isRec(d["init"]) ||
          d["init"]["type"] !== "CallExpression"
        )
          continue;
        const callee = d["init"]["callee"];
        const args = Arr.isArray(d["init"]["arguments"])
          ? d["init"]["arguments"]
          : [];
        if (
          isRec(callee) &&
          callee["type"] === "MemberExpression" &&
          isRec(callee["property"]) &&
          typeof callee["property"]["name"] === "string"
        ) {
          const method = callee["property"]["name"];
          if (
            method === "TaggedUnion" &&
            isRec(args[0]) &&
            args[0]["type"] === "ObjectExpression" &&
            Arr.isArray(args[0]["properties"])
          ) {
            found += 1;
            for (const prop of args[0]["properties"]) {
              if (!isRec(prop) || prop["type"] !== "ObjectProperty") continue;
              const name = keyNameOf(prop["key"]);
              if (name !== undefined) variants.push(name);
            }
          } else if (
            method === "Literals" &&
            isRec(args[0]) &&
            args[0]["type"] === "ArrayExpression" &&
            Arr.isArray(args[0]["elements"])
          ) {
            found += 1;
            for (const elem of args[0]["elements"]) {
              const s = staticString(elem);
              if (s !== undefined) variants.push(s);
            }
          }
        }
      }
    }
  }

  if (found === 0) return R.fail(`Outcome union '${unionName}' not found`);
  if (found > 1) return R.fail(`Ambiguous outcome union '${unionName}'`);
  if (variants.length === 0)
    return R.fail(`Outcome union '${unionName}' has no variants`);
  return R.succeed(Arr.dedupe(variants));
};

const isDiscriminantAccess = (node: unknown, discriminant: string): boolean =>
  isRec(node) &&
  node["type"] === "MemberExpression" &&
  node["computed"] !== true &&
  isRec(node["property"]) &&
  node["property"]["type"] === "Identifier" &&
  node["property"]["name"] === discriminant;

const extractHandledVariantsFromAdapter = (
  source: string,
  discriminant: string,
  knownVariants: ReadonlySet<string>
): R.Result<
  {
    readonly handled: ReadonlySet<string>;
    readonly stale: ReadonlySet<string>;
  },
  string
> => {
  const parsed = R.try({
    try: () => parse(source, TS_PARSE_OPTS),
    catch: (e) => (e instanceof Error ? e.message : String(e)),
  });
  if (R.isFailure(parsed)) return R.fail(parsed.failure);
  const handled = new Set<string>();
  const stale = new Set<string>();

  const recordCase = (lit: string): void => {
    if (knownVariants.has(lit)) handled.add(lit);
    else stale.add(lit);
  };

  const walk = (node: unknown): void => {
    if (Arr.isArray(node)) {
      for (const item of node) walk(item);
      return;
    }
    if (!isRec(node)) return;
    const t = node["type"];
    if (t === "SwitchStatement" && Arr.isArray(node["cases"])) {
      const disc = node["discriminant"];
      const matchesDisc =
        isDiscriminantAccess(disc, discriminant) ||
        (isRec(disc) &&
          disc["type"] === "Identifier" &&
          Arr.some(node["cases"], (c) => {
            const lit = isRec(c) ? staticString(c["test"]) : undefined;
            return lit !== undefined && knownVariants.has(lit);
          }));
      if (matchesDisc) {
        for (const c of node["cases"]) {
          if (!isRec(c) || c["test"] === null) continue;
          const lit = staticString(c["test"]);
          if (lit !== undefined) recordCase(lit);
        }
      }
    }
    if (
      t === "BinaryExpression" &&
      (node["operator"] === "===" || node["operator"] === "==")
    ) {
      if (isDiscriminantAccess(node["left"], discriminant)) {
        const lit = staticString(node["right"]);
        if (lit !== undefined) recordCase(lit);
      } else if (isDiscriminantAccess(node["right"], discriminant)) {
        const lit = staticString(node["left"]);
        if (lit !== undefined) recordCase(lit);
      }
    }
    if (t === "CallExpression") {
      const callee = node["callee"];
      const args = Arr.isArray(node["arguments"]) ? node["arguments"] : [];
      const isMatchTags =
        isRec(callee) &&
        callee["type"] === "MemberExpression" &&
        isRec(callee["property"]) &&
        (callee["property"]["name"] === "tags" ||
          callee["property"]["name"] === "tagsExhaustive");
      if (
        isMatchTags &&
        isRec(args[0]) &&
        args[0]["type"] === "ObjectExpression" &&
        Arr.isArray(args[0]["properties"])
      ) {
        for (const prop of args[0]["properties"]) {
          if (!isRec(prop) || prop["type"] !== "ObjectProperty") continue;
          const name = keyNameOf(prop["key"]);
          if (name !== undefined) recordCase(name);
        }
      }
    }
    for (const key of Rec.keys(node)) {
      if (key === "loc" || key === "start" || key === "end") continue;
      walk(node[key]);
    }
  };

  walk(parsed.success.program);
  return R.succeed({ handled, stale });
};

export const evaluateOutcomeUnion = (input: {
  readonly seamName: string;
  readonly union: OutcomeUnionDecl;
  readonly sourceMap: ReadonlyMap<string, string | null>;
  readonly findings: Array<ArchSeamFinding>;
}): void => {
  const { seamName, union, sourceMap, findings } = input;
  const push = (
    code: ArchSeamFinding["code"],
    message: string,
    target?: string
  ) =>
    findings.push({
      code,
      seamKind: "resource-registry",
      seamName,
      ...(target === undefined ? {} : { target }),
      message,
    });

  const defSrc = sourceMap.get(union.definition_file);
  if (defSrc === undefined || defSrc === null) {
    push(
      "missing-source",
      `Missing outcome union definition file: ${union.definition_file}`,
      union.definition_file
    );
    return;
  }
  const astVariantsRes = extractUnionVariantsFromAst(
    defSrc,
    union.name,
    union.discriminant
  );
  if (R.isFailure(astVariantsRes)) {
    push(
      "invalid-outcome-union",
      `${union.definition_file}: ${astVariantsRes.failure}`,
      union.definition_file
    );
    return;
  }
  const astVariants = sortStrings(astVariantsRes.success);
  if (union.variants !== undefined) {
    const declared = sortStrings(Arr.dedupe(union.variants));
    if (Arr.join(declared, "\0") !== Arr.join(astVariants, "\0")) {
      push(
        "outcome-union-drift",
        `Outcome union '${union.name}' declared variants [${Arr.join(declared, ", ")}] disagree with AST variants [${Arr.join(astVariants, ", ")}]`,
        union.definition_file
      );
    }
  }
  const variantSet = new Set(astVariants);
  for (const adapterFile of union.adapter_files) {
    const adapterSrc = sourceMap.get(adapterFile);
    if (adapterSrc === undefined || adapterSrc === null) {
      push(
        "missing-source",
        `Missing outcome adapter file: ${adapterFile}`,
        adapterFile
      );
      continue;
    }
    const inspected = extractHandledVariantsFromAdapter(
      adapterSrc,
      union.discriminant,
      variantSet
    );
    if (R.isFailure(inspected)) {
      push(
        "invalid-outcome-union",
        `Unable to parse adapter ${adapterFile}: ${inspected.failure}`,
        adapterFile
      );
      continue;
    }
    for (const variant of astVariants) {
      if (!inspected.success.handled.has(variant)) {
        push(
          "unhandled-outcome-variant",
          `Adapter ${adapterFile} does not explicitly handle outcome variant '${variant}' of '${union.name}'`,
          adapterFile
        );
      }
    }
    for (const stale of sortStrings([...inspected.success.stale])) {
      push(
        "stale-outcome-variant",
        `Adapter ${adapterFile} handles unknown/stale variant '${stale}' not in '${union.name}'`,
        adapterFile
      );
    }
  }
};
