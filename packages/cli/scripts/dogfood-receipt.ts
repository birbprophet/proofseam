import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import { between } from "effect/Number";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const ALLOWED_AXIOMS: ReadonlySet<string> = new Set(C.STANDARD_KERNEL_AXIOMS);

export const axiomsOf = (evidence: string): ReadonlyArray<string> => {
  const listed = /axioms: ([^;]+)/u.exec(evidence)?.[1];
  return listed === undefined
    ? []
    : Arr.filter(
        Arr.map(Str.split(",")(listed), (a) => Str.trim(a)),
        Str.isNonEmpty
      );
};

export const attributeReceipt = (input: {
  readonly moduleName: string;
  readonly receipts: ReadonlyArray<C.VerificationReceipt>;
}): Result.Result<C.VerificationReceipt, string> => {
  const { moduleName, receipts } = input;
  const [receipt] = receipts;
  if (receipt === undefined || receipts.length !== 1)
    return Result.fail(
      `${moduleName}: expected 1 receipt, got ${String(receipts.length)}`
    );
  if (receipt.moduleName !== moduleName)
    return Result.fail(`${moduleName}: receipt names ${receipt.moduleName}`);
  const open = Arr.filter(receipt.claims, (c) => c.status !== "proven");
  if (open.length > 0)
    return Result.fail(
      `${moduleName}: unproven claims ${Arr.join(
        Arr.map(open, (c) => c.name),
        ", "
      )}`
    );
  const bad = Arr.filter(
    Arr.flatMap(receipt.claims, (c) => axiomsOf(c.evidence)),
    (a) => !ALLOWED_AXIOMS.has(a)
  );
  if (bad.length > 0)
    return Result.fail(
      `${moduleName}: prohibited axioms ${Arr.join(Arr.dedupe(bad), ", ")}`
    );
  if (!C.receiptDischargesAll(receipt))
    return Result.fail(
      `${moduleName}: receipt does not discharge every theorem within budget`
    );
  return Result.succeed(receipt);
};

export const selectModules = (input: {
  readonly args: ReadonlyArray<string>;
  readonly modules: ReadonlyArray<string>;
}): Result.Result<ReadonlyArray<string>, string> => {
  const { args, modules } = input;
  if (args.length === 0) return Result.succeed(modules);
  const [flag, spec = ""] = args;
  const match = /^([1-9]\d{0,2})\/([1-9]\d{0,2})$/u.exec(spec);
  const index = Number(match?.[1] ?? 0);
  const total = Number(match?.[2] ?? 0);
  if (
    args.length !== 2 ||
    flag !== "--shard" ||
    !between(index, { minimum: 1, maximum: total }) ||
    !between(total, { minimum: 1, maximum: modules.length })
  )
    return Result.fail(
      `expected no arguments or --shard i/n with 1 <= i <= n <= ${String(modules.length)}`
    );
  return Result.succeed(
    Arr.filter(modules, (_, at) => at % total === index - 1)
  );
};
