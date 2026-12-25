import * as Arr from "effect/Array";
import * as Str from "effect/String";

import type { Finding } from "./analyze.ts";

export type Debt = ReadonlyMap<string, number>;

const WITNESS_CORE = "packages/core/src/witness/core.ts";
const owed = (use: string, count: number): readonly [string, number] => [
  `${WITNESS_CORE}: uses ${use} during module evaluation`,
  count,
];

export const KNOWN_DEBT: Debt = new Map([
  owed("fs.existsSync", 5),
  owed("fs.lstatSync", 5),
  owed("fs.realpathSync.native", 5),
  owed("fs.statSync", 15),
  owed("homedir", 6),
]);

const keyOf = ({ entry, reason }: Finding): string =>
  `${Str.replace(/:\d+$/u, "")(entry)}: ${reason}`;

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
