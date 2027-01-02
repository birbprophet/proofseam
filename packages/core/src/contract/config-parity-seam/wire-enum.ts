import type { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { evalOps as Ev } from "./eval-helpers.ts";
import type { ExtractionError } from "./lex-common.ts";
import * as Sch from "./schema.ts";
import { isWireConst, wireFailure } from "./ts-values.ts";

const { ConfigParityIdent, MAX_CONFIG_PARITY_ENUM_VARIANTS } = Sch;

const stringEnum = (
  resolvedDeclId: string,
  named: boolean,
  members: ReadonlyArray<readonly [string | undefined, string | undefined]>
): Result.Result<Sch.ExtractedBinding, ExtractionError> => {
  const variants: Array<Sch.ParityEnumVariant> = [];
  const names = new Set<string>();
  const values = new Set<string>();
  for (const [key, value] of members) {
    const name = named ? key : value;
    if (!S.is(ConfigParityIdent)(name) || !S.is(ConfigParityIdent)(value))
      return wireFailure(
        `Expected a bounded literal string at index ${String(variants.length)}`
      );
    if (names.has(name) || values.has(value))
      return wireFailure(
        `Duplicate wire enum name or value at index ${String(variants.length)}`
      );
    names.add(name);
    values.add(value);
    variants.push({ name, value: { kind: "string", value } });
  }
  if (
    !Arr.isReadonlyArrayNonEmpty(variants) ||
    variants.length > MAX_CONFIG_PARITY_ENUM_VARIANTS
  )
    return wireFailure("Invalid wire enum size");
  return Result.succeed({
    resolvedDeclId,
    named,
    value: { kind: "enum", variants },
  });
};

const tsWireEnum = (
  program: ReturnType<typeof parse>["program"],
  selector: string
): Result.Result<Sch.ExtractedBinding, ExtractionError> => {
  const [head, next] = program.body;
  const query = Ev.getCompanionQuery(program, selector);
  const companion =
    head?.type === "ImportDeclaration" &&
    program.body.length === 3 &&
    query?.type === "TSTypeQuery" &&
    !query.typeArguments &&
    query.exprName.type === "TSQualifiedName" &&
    query.exprName.left.type === "Identifier" &&
    query.exprName.left.name === selector &&
    query.exprName.right.name === "Type";
  const imported = head?.type === "ImportDeclaration" ? head : undefined;
  const statement = imported === undefined ? head : next;
  if (
    (program.body.length !== (imported === undefined ? 1 : 2) && !companion) ||
    statement?.type !== "ExportNamedDeclaration" ||
    Arr.some(program.directives, (d) => d.value.value !== "use strict")
  )
    return wireFailure(
      "Expected one direct wire enum export and no other statements"
    );
  const decl = statement.declaration;
  if (decl === null || decl === undefined)
    return wireFailure("Re-exported wire enum");
  if ("declare" in decl && decl.declare)
    return wireFailure("Ambient wire enum");
  const offset = String(decl.start);
  if (
    imported === undefined &&
    decl.type === "TSEnumDeclaration" &&
    decl.id.name === selector &&
    !decl.const
  )
    return stringEnum(
      offset,
      true,
      Ev.extractTsEnumMemberPairs(decl.body.members)
    );
  if (
    imported === undefined &&
    decl.type === "TSTypeAliasDeclaration" &&
    decl.id.name === selector &&
    !decl.typeParameters
  )
    return stringEnum(
      offset,
      false,
      Ev.extractTsUnionMemberPairs(decl.typeAnnotation)
    );
  if (
    decl.type !== "VariableDeclaration" ||
    decl.kind !== "const" ||
    decl.declarations.length !== 1
  )
    return wireFailure("Expected a string enum, literal union or single const");
  const binding = decl.declarations[0];
  if (
    binding?.id.type !== "Identifier" ||
    binding.id.name !== selector ||
    binding.id.typeAnnotation
  )
    return wireFailure("Expected an unannotated wire enum binding");
  const call = binding.init;
  if (
    imported === undefined &&
    call?.type === "TSAsExpression" &&
    isWireConst(call.typeAnnotation) &&
    call.expression.type === "ObjectExpression"
  )
    return stringEnum(
      offset,
      true,
      Ev.extractTsObjectMemberPairs(call.expression.properties)
    );
  const spec = imported?.specifiers[0];
  if (
    imported?.source.value !== "effect/Schema" ||
    imported.importKind !== "value" ||
    imported.specifiers.length !== 1 ||
    spec?.type !== "ImportNamespaceSpecifier" ||
    ("importKind" in spec && spec.importKind !== "value") ||
    (imported.attributes?.length ?? 0) !== 0
  )
    return wireFailure("Expected an effect/Schema namespace value import");
  if (
    call?.type !== "CallExpression" ||
    call.typeArguments ||
    call.callee.type !== "MemberExpression" ||
    call.callee.computed ||
    call.callee.object.type !== "Identifier" ||
    call.callee.object.name !== spec.local.name ||
    call.callee.property.type !== "Identifier" ||
    call.arguments.length !== 1
  )
    return wireFailure("Expected a direct one-argument Effect literal schema");
  const arg = call.arguments[0];
  const method = call.callee.property.name;
  if (method === "Literal" && arg?.type === "StringLiteral")
    return stringEnum(offset, false, [[undefined, arg.value]]);
  const array =
    arg?.type === "TSAsExpression" && isWireConst(arg.typeAnnotation)
      ? arg.expression
      : arg;
  if (method === "Literals" && array?.type === "ArrayExpression")
    return stringEnum(
      offset,
      false,
      Ev.extractTsArrayMemberPairs(array.elements)
    );
  return wireFailure("Expected Literal(string) or Literals([...])");
};

export const wireEnumOps = { stringEnum, tsWireEnum };
