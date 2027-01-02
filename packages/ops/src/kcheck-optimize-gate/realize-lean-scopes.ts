import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import {
  FILE_SECTIONS,
  LEAN_CHAR_RE,
  LEAN_RAW_RE,
  LEAN_SCOPE_RE,
  type LeanScope,
  namespaceOf,
  realizeSupportOps,
  splitName,
} from "./realize-support.ts";

export const maskLean = (lean: string) => {
  const docs: Array<{ readonly end: number; readonly text: string }> = [];
  let code = "";
  for (let i = 0; i < lean.length;) {
    let end = i + 1;
    const fresh = !/[\w.'!?»]/u.test(lean[i - 1] ?? "");
    const rest = fresh && /['r]/u.test(lean[i] ?? "") ? Str.slice(i)(lean) : "";
    const rawString = LEAN_RAW_RE.exec(rest)?.[1];
    const character = LEAN_CHAR_RE.exec(rest)?.[0];
    if (Str.startsWith("--")(Str.slice(i, i + 2)(lean))) {
      while (end < lean.length && lean[end] !== "\n") end += 1;
    } else if (Str.slice(i, i + 2)(lean) === "/-") {
      let depth = 1;
      end = i + 2;
      while (end < lean.length && depth > 0) {
        const pair = Str.slice(end, end + 2)(lean);
        if (pair === "/-" || pair === "-/") {
          depth += pair === "/-" ? 1 : -1;
          end += 2;
        } else end += 1;
      }
      if (lean[i + 2] === "-")
        docs.push({ end, text: Str.trim(Str.slice(i + 3, end - 2)(lean)) });
    } else if (lean[i] === "«") {
      while (end < lean.length && lean[end] !== "»") end += 1;
      end += 1;
      const inner = Str.replaceAll(/[^\n]/gu, "«")(Str.slice(i, end - 1)(lean));
      code += lean[end - 1] === "»" ? `${inner}»` : inner;
      i = end;
      continue;
    } else if (rawString !== undefined) {
      const searchStart = i + rawString.length + 2;
      const closeOffset = Str.indexOf(`"${Str.repeat(rawString.length)("#")}`)(
        Str.slice(searchStart)(lean)
      );
      end = Option.isNone(closeOffset)
        ? lean.length
        : searchStart + closeOffset.value + rawString.length + 1;
    } else if (lean[i] === '"') {
      while (end < lean.length && lean[end] !== '"')
        end += lean[end] === "\\" ? 2 : 1;
      end += 1;
    } else if (character !== undefined) {
      end = i + character.length;
    } else {
      code += lean[i] ?? "";
      i += 1;
      continue;
    }
    code += Str.replaceAll(/[^\n]/gu, " ")(Str.slice(i, end)(lean));
    i = end;
  }
  return { code, docs };
};

const isFilePreamble = (stack: ReadonlyArray<LeanScope>): boolean =>
  stack.length === FILE_SECTIONS.length &&
  Arr.every(
    stack,
    (scope, i) =>
      scope.kind === "section" &&
      scope.name === "" &&
      scope.opening === FILE_SECTIONS[i]
  );

const closeScopes = (
  stack: ReadonlyArray<LeanScope>,
  name: string
): ReadonlyArray<LeanScope> | undefined => {
  const closing = splitName(name);
  const kept = Arr.dropRight(stack, closing.length);
  const popped = Arr.drop(stack, kept.length);
  return popped.length === closing.length &&
    Arr.every(popped, (scope, i) => scope.name === closing[i])
    ? kept
    : undefined;
};

export const readLeanScopes = (code: string) => {
  let stack: ReadonlyArray<LeanScope> = [];
  let preamble: ReadonlyArray<LeanScope> | undefined;
  const faults: Array<string> = [];
  const changes = Arr.map(
    Arr.fromIterable(Str.matchAll(LEAN_SCOPE_RE)(code)),
    (hit) => {
      const word = hit[1] ?? hit[3] ?? "";
      const name = hit[2] ?? hit[4] ?? "";
      const at = hit.index ?? 0;
      if (Str.includes("«")(name)) faults.push(`escaped scope ${word}`);
      if (word === "end") {
        const kept = closeScopes(stack, name);
        if (kept === undefined) faults.push(Str.trim(`unmatched end ${name}`));
        stack = kept ?? stack;
      } else if (word === "namespace" || word === "section") {
        if (word === "namespace") preamble ??= stack;
        stack = [
          ...stack,
          ...Arr.map(splitName(name), (part): LeanScope => ({
            kind: word,
            name: part,
            opening: realizeSupportOps.openingOf(code, at, word),
          })),
        ];
      } else
        stack = [
          ...stack,
          {
            kind: "mutual",
            name: "",
            opening: realizeSupportOps.openingOf(code, at, word),
          },
        ];
      return { at, scope: namespaceOf(stack) };
    }
  );
  const opened = preamble ?? [];
  if (!isFilePreamble(opened)) faults.push("unexpected file-level scopes");
  const kept = Arr.takeWhile(stack, (scope, i) => scope === opened[i]);
  if (kept.length < opened.length) faults.push("closed file-level section");
  for (const scope of Arr.drop(stack, kept.length))
    faults.push(Str.trim(`unclosed ${scope.kind} ${scope.name}`));
  return {
    faults,
    scopeAt: (position: number): string => {
      const last = Arr.findLast(changes, (change) => change.at < position);
      return last._tag === "Some" ? last.value.scope : "";
    },
  };
};
