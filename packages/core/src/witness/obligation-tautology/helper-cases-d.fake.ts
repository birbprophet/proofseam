import {
  type Code,
  UNRESOLVED,
} from "./shared.fake.ts";

export const HELPER_CASES_D: ReadonlyArray<
  readonly [name: string, source: string, expected: ReadonlyArray<Code>]
> = [
  [
    "loop-roaming-overridden-push-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    jobs.push = () => 0;
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(0);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-object-assign-literal-push-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    Object.assign(jobs, { push: () => 0 });
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(0);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-object-assign-unknown-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>, patch: any) => {
    const jobs: Array<number> = [];
    Object.assign(jobs, patch);
    jobs.length = 0;
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(0);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-proto-tamper-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    Object.defineProperty(jobs, "push", { value: () => 0 });
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(0);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-length-accessor-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
const decoy = { get length() { return 0; } };
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    ext(decoy);
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(0);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-pop-shift-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.pop();
        jobs.shift();
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(0);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-break-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
      ext(h1());
      jobs.push(op);
      break;
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-return-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
      ext(h1());
      jobs.push(op);
      return;
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-throw-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
      ext(h1());
      jobs.push(op);
      throw 1;
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-pop-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
        jobs.pop();
      } else if (jobs.length > 0) {
        expect(jobs[0]).toBe(op);
      }
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-shift-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
        jobs.shift();
      } else if (jobs.length > 0) {
        expect(jobs[0]).toBe(op);
      }
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-splice-delete-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
        jobs.splice(0, 1);
      } else if (jobs.length > 0) {
        expect(jobs[0]).toBe(op);
      }
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-continue-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
      if (op === 0) {
        ext(h1());
        jobs.push(op);
        continue;
      }
    }
  },
});`,
    [],
  ],
  [
    "loop-roaming-push-then-continue-outer-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    outer: for (const _a of cmds) {
      const jobs: Array<number> = [];
      for (const op of cmds) {
        if (jobs.length > 0) expect(jobs[0]).toBe(op);
        ext(h1());
        jobs.push(op);
        continue outer;
      }
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-do-while-false-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    do {
      if (jobs.length > 0) expect(jobs[0]).toBe(cmds[0]);
      ext(h1());
      jobs.push(cmds[0] ?? 0);
    } while (false);
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-continue-try-finally-pop-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      try {
        if (jobs.length > 0) expect(jobs[0]).toBe(op);
        ext(h1());
        jobs.push(op);
        continue;
      } finally {
        jobs.pop();
      }
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-nested-do-while-break-outer-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    outer: for (const op of cmds) {
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
      ext(h1());
      jobs.push(op);
      do {
        break outer;
      } while (false);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-nested-do-while-return-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
      ext(h1());
      jobs.push(op);
      do {
        return;
      } while (false);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-nested-do-while-throw-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
      ext(h1());
      jobs.push(op);
      do {
        throw 1;
      } while (false);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-push-pop-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
        jobs.push(op);
        jobs.pop();
      } else if (jobs.length > 0) {
        expect(jobs[0]).toBe(op);
      }
    }
  },
});`,
    [],
  ],
  [
    "loop-roaming-push-push-shift-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
        jobs.push(op);
        jobs.shift();
      } else if (jobs.length > 0) {
        expect(jobs[0]).toBe(op);
      }
    }
  },
});`,
    [],
  ],
  [
    "loop-roaming-push-push-splice-delete-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
        jobs.push(op);
        jobs.splice(0, 1);
      } else if (jobs.length > 0) {
        expect(jobs[0]).toBe(op);
      }
    }
  },
});`,
    [],
  ],
];
