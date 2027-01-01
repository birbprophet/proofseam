import * as fs from "node:fs";
import * as path from "node:path";

import { NodeTerminal } from "@effect/platform-node";
import type * as V from "@proofseam/core/verifier";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import type { CliError } from "effect/cli";
import * as E from "effect/Effect";
import * as Layer from "effect/Layer";
import * as D from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Sink from "effect/Sink";
import * as Stdio from "effect/Stdio";
import * as Stream from "effect/Stream";
import * as T from "effect/String";

export type AnyRecValue =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | symbol
  | RegExp
  | Error
  | ((...args: ReadonlyArray<never>) => unknown)
  | ReadonlyArray<AnyRecValue>
  | { readonly [key: string]: AnyRecValue };
export type AnyRec = Record<string, AnyRecValue>;

export const isRec = (v: unknown): v is AnyRec =>
  typeof v === "object" && v !== null && !A.isArray(v);
export const propS = (o: {
  readonly v: unknown;
  readonly k: string;
}): string | null => {
  if (!isRec(o.v)) return null;
  const val = o.v[o.k];
  return typeof val === "string" ? val : null;
};
export const propN = (o: {
  readonly v: unknown;
  readonly k: string;
}): number | null => {
  if (!isRec(o.v)) return null;
  const val = o.v[o.k];
  return typeof val === "number" ? val : null;
};
export const ws = (s: string) => new Set(T.split(" ")(s));
export const isDir = (p: string) =>
  fs.statSync(p, { throwIfNoEntry: false })?.isDirectory() === true;
export const causeMsg = (e: unknown) =>
  e instanceof Error ? e.message : String(e);
export const lineAt = (o: { readonly src: string; readonly off: number }) =>
  T.split("\n")(T.slice(0, o.off)(o.src)).length;
const identOf = (v: unknown) =>
  propS({ v, k: "type" }) === "Identifier" ? propS({ v, k: "name" }) : null;
export const memberChain = (v: unknown): ReadonlyArray<string> | null => {
  const id = identOf(v);
  if (id !== null) return [id];
  if (!isRec(v) || v["type"] !== "MemberExpression" || v["computed"] === true)
    return null;
  const obj = memberChain(v["object"]);
  const p = identOf(v["property"]);
  return obj !== null && p !== null ? [...obj, p] : null;
};
export const stripGlobal = (c: ReadonlyArray<string>) =>
  c[0] === "globalThis" || c[0] === "window" || c[0] === "self"
    ? c.slice(1)
    : c;
export const walkAst = (o: {
  readonly node: unknown;
  readonly visit: (n: AnyRec) => void;
  readonly skip?: (n: AnyRec) => string;
}): void => {
  const pending = [o.node];
  while (pending.length > 0) {
    const n = pending.pop();
    if (A.isArray(n)) {
      for (let i = n.length - 1; i >= 0; i -= 1) pending.push(n[i]);
    } else if (isRec(n)) {
      o.visit(n);
      const sk = o.skip?.(n) ?? "";
      for (const [k, v] of D.toEntries(n).reverse())
        if (k !== sk) pending.push(v);
    }
  }
};

export const decJson = S.decodeUnknownResult(S.fromJsonString(S.Unknown));
export const encJson = S.encodeUnknownSync(S.fromJsonString(S.Unknown));
export const insideCwd = (i: {
  readonly cwd: string;
  readonly file: string;
}) => {
  const rel = path.relative(i.cwd, i.file);
  if (rel === "" || rel === ".." || path.isAbsolute(rel)) return undefined;
  return T.startsWith(`..${path.sep}`)(rel) ? undefined : rel;
};
export const errorMessage = (c: Cause.Cause<unknown>) =>
  causeMsg(Cause.squash(c));

export const formatAssaySummary = (
  reports: ReadonlyArray<V.AssayReport>
): string => {
  if (reports.length === 0) return "none";
  return A.join(
    A.map(
      reports,
      (r) =>
        `${r.target}=${r.verdict}(killed=${String(r.killed)}/${String(r.total)},holes=${String(r.holes)})`
    ),
    ", "
  );
};

const MIN_AUDIT_TIMEOUT_MS = 1;
const MAX_AUDIT_TIMEOUT_MS = 3_600_000;
const AUDIT_TIMEOUT_INT = /^[1-9]\d*$/u;
export const parseAuditTimeoutMs = (
  raw: string | undefined
): R.Result<number | undefined, string> => {
  if (raw === undefined) return R.succeed(undefined);
  if (!AUDIT_TIMEOUT_INT.test(raw))
    return R.fail(
      `Invalid --audit-timeout-ms: expected positive integer in ${String(MIN_AUDIT_TIMEOUT_MS)}..${String(MAX_AUDIT_TIMEOUT_MS)}, got ${raw}`
    );
  const n = Number(raw);
  if (
    !Number.isSafeInteger(n) ||
    n < MIN_AUDIT_TIMEOUT_MS ||
    n > MAX_AUDIT_TIMEOUT_MS
  )
    return R.fail(
      `Out-of-range --audit-timeout-ms: expected ${String(MIN_AUDIT_TIMEOUT_MS)}..${String(MAX_AUDIT_TIMEOUT_MS)}, got ${raw}`
    );
  return R.succeed(n);
};

const UTF8_DECODER = new TextDecoder("utf-8", {
  fatal: true,
  ignoreBOM: true,
});

export const decodeStrictUtf8 = (i: {
  readonly bytes: Uint8Array;
  readonly label: string;
}): R.Result<string, string> =>
  R.try({
    try: () => UTF8_DECODER.decode(i.bytes),
    catch: () => `Invalid UTF-8 encoding: ${i.label}`,
  });

interface PathInput {
  readonly targetPath: string;
  readonly kind: "file" | "directory";
  readonly label: string;
}

export const inspectUnlinkedPath = (
  i: PathInput
): R.Result<string | undefined, string> => {
  const { targetPath, kind, label } = i;
  const abs = path.resolve(targetPath);
  const { root } = path.parse(abs);
  const rest = T.slice(root.length)(abs);
  const parts =
    rest === "" ? [] : A.filter(T.split(path.sep)(rest), (part) => part !== "");
  let cur = root;
  if (parts.length === 0) {
    const stRes = R.try({
      try: () => fs.lstatSync(cur, { throwIfNoEntry: false }),
      catch: () => `Unable to inspect ${label}: ${targetPath}`,
    });
    if (R.isFailure(stRes)) return R.fail(stRes.failure);
    const st = stRes.success;
    if (st === undefined || st.isSymbolicLink())
      return R.fail(
        `${label} is missing or traverses a symlink: ${targetPath}`
      );
    if (kind === "file" ? !st.isFile() : !st.isDirectory())
      return R.fail(
        `${label} is not a ${kind === "file" ? "regular file" : "directory"}: ${targetPath}`
      );
    return R.succeed(abs);
  }
  for (let idx = 0; idx < parts.length; idx += 1) {
    cur = path.join(cur, parts[idx] ?? "");
    const stRes = R.try({
      try: () => fs.lstatSync(cur, { throwIfNoEntry: false }),
      catch: () => `Unable to inspect ${label}: ${targetPath}`,
    });
    if (R.isFailure(stRes)) return R.fail(stRes.failure);
    const st = stRes.success;
    if (st === undefined) return R.succeed(undefined);
    if (st.isSymbolicLink())
      return R.fail(`${label} traverses a symlink: ${targetPath}`);
    const isLeaf = idx === parts.length - 1;
    if (!isLeaf && !st.isDirectory())
      return R.fail(`${label} parent is not a directory: ${targetPath}`);
    if (isLeaf && (kind === "file" ? !st.isFile() : !st.isDirectory()))
      return R.fail(
        `${label} is not a ${kind === "file" ? "regular file" : "directory"}: ${targetPath}`
      );
  }
  const realRes = R.try({
    try: () => fs.realpathSync.native(abs),
    catch: () => `Unable to resolve ${label}: ${targetPath}`,
  });
  if (R.isFailure(realRes)) return R.fail(realRes.failure);
  if (realRes.success !== abs)
    return R.fail(`${label} traverses a symlink: ${targetPath}`);
  return R.succeed(abs);
};

export const verifyUnlinkedPath = (i: PathInput): R.Result<string, string> =>
  R.flatMap(inspectUnlinkedPath(i), (file) =>
    file === undefined
      ? R.fail(`${i.label} is missing: ${i.targetPath}`)
      : R.succeed(file)
  );

export const requireUnlinkedPath = ({
  targetPath,
  kind,
}: Omit<PathInput, "label">) =>
  R.getOrThrowWith(
    verifyUnlinkedPath({ targetPath, kind, label: "Input" }),
    (message) => new Error(message)
  );

const READ_OPEN_FLAGS =
  fs.constants.O_RDONLY |
  fs.constants.O_NOFOLLOW |
  ("O_NONBLOCK" in fs.constants ? fs.constants.O_NONBLOCK : 0);

export const readUtf8Strict = (file: string | number) => {
  let bytes: Buffer;
  if (typeof file === "number") {
    bytes = fs.readFileSync(file);
  } else {
    const target = requireUnlinkedPath({ targetPath: file, kind: "file" });
    const fd = fs.openSync(target, READ_OPEN_FLAGS);
    try {
      if (!fs.fstatSync(fd).isFile())
        throw new Error(`Not a regular file: ${file}`);
      bytes = fs.readFileSync(fd);
    } finally {
      fs.closeSync(fd);
    }
  }
  return R.getOrThrowWith(
    decodeStrictUtf8({ bytes, label: String(file) }),
    (message) => new Error(message)
  );
};

export const readGateInput = E.fnUntraced(function* (
  input: string | undefined
) {
  const stdin = input === undefined || input === "-";
  const label = stdin ? "stdin" : input;
  const unreadable = `Input unreadable: ${label}`;
  return yield* E.result(
    E.try({
      try: () => readUtf8Strict(stdin ? 0 : input),
      catch: (cause) => `${unreadable}: ${causeMsg(cause)}`,
    })
  );
});

export const cliTerminalLayer = Layer.merge(
  Layer.succeed(
    Stdio.Stdio,
    Stdio.make({
      args: E.succeed([]),
      stdin: Stream.empty,
      stdout: () => Sink.drain,
      stderr: () => Sink.drain,
    })
  ),
  NodeTerminal.layer
);
export const cliErrMessage = (e: CliError.CliError) =>
  e._tag === "ShowHelp" && e.errors.length > 0
    ? (e.errors[0]?.message ?? e.message)
    : e.message;
