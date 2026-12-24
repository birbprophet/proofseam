import * as Arr from "effect/Array";
import * as Str from "effect/String";

import {
  type Args,
  badAx,
  CONST_RE,
  CONST_SRC,
  fail,
  hexHash,
  joinCsv,
  KERNEL_PIN,
  LIST_SRC,
  re,
  sortStr,
  spf,
  splitCsv,
} from "./types.ts";

export const resolveForbiddenDecls = (raw: Args): Args => {
  for (const name of raw) {
    if (!CONST_RE.test(name))
      fail({ msg: `Invalid forbidden declaration: ${name}` });
    if (badAx(name))
      fail({ msg: `Always refused, cannot be a forbidden seam: ${name}` });
  }
  return Arr.dedupe(sortStr(raw));
};

export const forbiddenDigests = (names: Args): Args =>
  names.length === 0 ? [] : [hexHash(`forbid:${Arr.join([...names], "\0")}`)];

export const checkForbiddenDecls = ({
  out,
  nonce,
  names,
  theorems,
}: {
  readonly out: string;
  readonly nonce: string;
  readonly names: Args;
  readonly theorems: Args;
}): void => {
  const lines = Str.split("\n")(out);
  if (
    lines[0] !== `${nonce}:${KERNEL_PIN.startMarker}` ||
    lines[lines.length - 2] !== `${nonce}:END` ||
    lines[lines.length - 1] !== ""
  )
    spf("Forbidden declaration check spoofing or bad version");
  const rowRe = re({
    s: `^${nonce}:(FORBID|SEAM):(${CONST_SRC}):(${LIST_SRC})$`,
  });
  const rows = Arr.map(lines.slice(1, -2), (line, i) => {
    const m = rowRe.exec(line);
    if (m === null || m[1] !== (i < names.length ? "FORBID" : "SEAM"))
      spf("Forbidden declaration check spoofing");
    return { name: m[2] ?? "", found: splitCsv(m[3] ?? "") };
  });
  const [asked, checked] = [
    Arr.take(rows, names.length),
    Arr.drop(rows, names.length),
  ];
  const same = (got: Args, want: Args) =>
    Arr.join(sortStr(got), ",") === Arr.join(sortStr(want), ",");
  if (
    !same(
      Arr.map(asked, (r) => r.name),
      names
    ) ||
    !same(
      Arr.map(checked, (r) => r.name),
      theorems
    ) ||
    !Arr.every(checked, (r) => Arr.every(r.found, (f) => names.includes(f)))
  )
    spf("Forbidden declaration check does not cover the receipt");
  const missing = Arr.filter(asked, (r) => r.found.length === 0);
  if (missing.length > 0)
    fail({
      msg: `Forbidden declaration not found: ${joinCsv(Arr.map(missing, (r) => r.name))}`,
      code: "unresolved-dependency",
    });
  const hits = Arr.filter(checked, (r) => r.found.length > 0);
  if (hits.length > 0)
    fail({
      msg: `Forbidden dependency: ${joinCsv(Arr.map(hits, (r) => `${r.name} -> ${Arr.join(r.found, " and ")}`))}`,
      code: "forbidden-dependency",
    });
};
