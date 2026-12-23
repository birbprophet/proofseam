import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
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

export const selectShard = <A>(input: {
  readonly items: ReadonlyArray<A>;
  readonly args: ReadonlyArray<string>;
}): Result.Result<ReadonlyArray<A>, string> => {
  const { args, items } = input;
  if (args.length === 0) return Result.succeed(items);
  const spec = /^([1-9]\d?)\/([1-9]\d?)$/u.exec(args[1] ?? "");
  const [index, total] = [Number(spec?.[1]), Number(spec?.[2])];
  if (args.length !== 2 || args[0] !== "--shard")
    return Result.fail(`expected --shard <i/n>, got ${Arr.join(args, " ")}`);
  const selected = Arr.filter(items, (_, at) => at % total === index - 1);
  return selected.length === 0
    ? Result.fail(`shard ${String(index)}/${String(total)} selects nothing`)
    : Result.succeed(selected);
};
