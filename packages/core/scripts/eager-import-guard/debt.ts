import * as Arr from "effect/Array";

import type { Finding } from "./analyze.ts";

export type Debt = ReadonlyMap<string, number>;

export const KNOWN_DEBT: Debt = new Map();

const keyOf = ({ entry, file, offset, reason }: Finding): string =>
  `${entry} -> ${file}@${String(offset)}: ${reason}`;

const describe = ({ file, line, reason, via }: Finding): string =>
  `${file}:${String(line)}: ${reason}${via.length === 0 ? "" : ` (reached from ${Arr.join(via, " -> ")})`}`;

export const settle = ({
  findings,
  debt,
}: {
  readonly findings: ReadonlyArray<Finding>;
  readonly debt: Debt;
}): ReadonlyArray<string> => {
  const seen = new Map<string, number>();
  for (const finding of findings)
    seen.set(keyOf(finding), (seen.get(keyOf(finding)) ?? 0) + 1);
  return [
    ...Arr.map(
      Arr.filter(findings, (finding) => {
        const key = keyOf(finding);
        return (seen.get(key) ?? 0) > (debt.get(key) ?? 0);
      }),
      describe
    ),
    ...Arr.flatMap([...debt], ([key, count]) =>
      (seen.get(key) ?? 0) < count
        ? [`the recorded debt is paid, so lower its count: ${key}`]
        : []
    ),
  ];
};
