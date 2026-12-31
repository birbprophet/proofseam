declare const process: {
  readonly stdout: { readonly write: (chunk: string) => unknown };
};

const BASE = 18446744073709551610n;
const COUNT = 4;

interface Row {
  readonly tick: number;
  readonly counter: string;
  readonly signedDelta: string;
  readonly ratio: number;
  readonly active: boolean;
}

const formatRow = (row: Row): string =>
  `{"tick":${String(row.tick)},"state":{"counter":"${row.counter}","signed_delta":"${row.signedDelta}","ratio":${String(row.ratio)},"active":${String(row.active)}}}`;

for (let tick = 0; tick < COUNT; tick += 1) {
  process.stdout.write(
    `${formatRow({
      tick,
      counter: String(BASE + BigInt(tick)),
      signedDelta: String(tick - 2),
      ratio: tick / 4,
      active: tick >= 2,
    })}\n`
  );
}

process.stdout.write(`{"end":${String(COUNT)}}\n`);
