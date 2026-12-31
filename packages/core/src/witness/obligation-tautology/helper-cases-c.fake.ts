import {
  CIRCULAR,
  type Code,
  UNRESOLVED,
  VACUOUS,
} from "./shared.fake.ts";

export const HELPER_CASES_C: ReadonlyArray<
  readonly [name: string, source: string, expected: ReadonlyArray<Code>]
> = [
  [
    "plain-roaming-keeps-unescaped-object-provenance-json",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(fc.integer(), (x) => {
    const w: any = { a: {} };
    w[x] = 1;
    JSON.stringify(w);
    const m = { r: x };
    JSON.stringify(1);
    assert(m.r === x);
  })
);`,
    [CIRCULAR],
  ],
  [
    "regex-test-with-overridden-regexp-exec-valid",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(fc.integer(), (x) => {
    let y = x;
    const old = RegExp.prototype.exec;
    RegExp.prototype.exec = () => {
      y = 0;
      return null;
    };
    /a/.test("a");
    RegExp.prototype.exec = old;
    assert(y === x);
  })
);`,
    [],
  ],
  [
    "unrelated-exec-key-does-not-suppress-regex-vacuity",
    `import * as fc from "fast-check";
fc.assert(
  fc.property(fc.integer(), (x) => {
    const unrelated = { exec: 1 };
    /a/.test("a");
    return true;
  })
);`,
    [VACUOUS],
  ],
  [
    "regex-test-with-define-property-override-valid",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(fc.integer(), (x) => {
    let y = x;
    Object.defineProperty(RegExp.prototype, "exec", {
      value: () => {
        y = 0;
        return null;
      },
    });
    /a/.test("a");
    assert(y === x);
  })
);`,
    [],
  ],
  [
    "regex-test-with-object-assign-override-valid",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(fc.integer(), (x) => {
    let y = x;
    Object.assign(RegExp.prototype, {
      exec: () => {
        y = 0;
        return null;
      },
    });
    /a/.test("a");
    assert(y === x);
  })
);`,
    [],
  ],
  [
    "genuine-valueof-map-coercion-valid",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(
    fc.integer().map((n) => ({
      valueOf() {
        assert(n > 0);
        return 1;
      },
    })),
    (x) => {
      +x;
      return true;
    }
  )
);`,
    [],
  ],
  [
    "genuine-tostring-map-coercion-valid",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(
    fc.integer().map((n) => ({
      toString() {
        assert(n > 0);
        return "1";
      },
    })),
    (x) => {
      String(x);
      return true;
    }
  )
);`,
    [],
  ],
  [
    "genuine-toprimitive-map-coercion-valid",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(
    fc.integer().map((n) => ({
      [Symbol.toPrimitive]() {
        assert(n > 0);
        return 1;
      },
    })),
    (x) => {
      +x;
      return true;
    }
  )
);`,
    [],
  ],
  [
    "genuine-array-join-map-coercion-valid",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(
    fc.integer().map((n) => {
      const a: any = [1];
      a.join = () => {
        assert(n > 0);
        return "1";
      };
      return a;
    }),
    (x) => {
      String(x);
      return true;
    }
  )
);`,
    [],
  ],
  [
    "unrelated-join-key-does-not-make-constant-live-add",
    `import * as fc from "fast-check";
fc.assert(
  fc.property(fc.integer(), (x) => {
    const a = { join: 1 };
    x + 1;
    return true;
  })
);`,
    [VACUOUS],
  ],
  [
    "unrelated-join-key-does-not-make-constant-live-computed",
    `import * as fc from "fast-check";
fc.assert(
  fc.property(fc.integer(), (x) => {
    const a = { join: 1 };
    ({})[x];
    return true;
  })
);`,
    [VACUOUS],
  ],
  [
    "exported-wrapper-shadowed-param-valid",
    `export function run(o: any) {
  return checkTape({ ...o });
}
function unrelated(run: any) {
  return run;
}`,
    [],
  ],
  [
    "exported-wrapper-shadowed-local-valid",
    `export function run(o: any) {
  return checkTape({ ...o });
}
function unrelated() {
  const run = 1;
  return run;
}`,
    [],
  ],
  [
    "exported-wrapper-shadowed-catch-valid",
    `export function run(o: any) {
  return checkTape({ ...o });
}
try {
} catch (run) {
  console.log(run);
}`,
    [],
  ],
  [
    "exported-wrapper-arguments-prop-key-valid",
    `export function run(o: any) {
  const metadata = { arguments: 0 };
  return checkTape({ ...o });
}`,
    [],
  ],
  [
    "exported-wrapper-arguments-nested-fn-valid",
    `export function run(o: any) {
  function inner() {
    return arguments;
  }
  return checkTape({ ...o });
}`,
    [],
  ],
  [
    "exported-wrapper-arguments-nested-method-valid",
    `export function run(o: any) {
  const obj = {
    inner() {
      return arguments;
    },
  };
  return checkTape({ ...o });
}`,
    [],
  ],
  [
    "exported-wrapper-arguments-arrow-capture-unresolved",
    `export function run(o: any) {
  const inner = () => {
    arguments[0].prop = () => Effect.void;
  };
  inner();
  return checkTape({ ...o });
}`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-self-fn-expr-ref-unresolved",
    `export const foo = function run(o: any) {
  return o ? run.call(null, { ...o }) : checkTape({ ...o });
};`,
    [UNRESOLVED],
  ],
  [
    "loop-mutated-array-push-after-roaming-valid",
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
    const jobs: Array<{ readonly id: number }> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push({ id: op });
      } else if ((op === 1 || op === 2) && jobs.length > 0) {
        expect(jobs[0]?.id).toBe(0);
      }
      if (jobs.length > 0) expect(jobs[0]?.id).toBe(0);
    }
  },
});`,
    [],
  ],
  [
    "loop-mutated-array-unshift-after-roaming-valid",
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
        jobs.unshift(op);
      } else if (op === 1 && jobs.length > 0) {
        expect(jobs[0]).toBe(0);
      }
    }
  },
});`,
    [],
  ],
  [
    "loop-mutated-array-splice-insert-after-roaming-valid",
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
        jobs.splice(0, 0, op);
      } else if (op === 1 && jobs.length > 0) {
        expect(jobs[0]).toBe(0);
      }
    }
  },
});`,
    [],
  ],
  [
    "loop-mutated-array-push-in-helper-after-roaming-valid",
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
    const record = (v: number) => {
      jobs.push(v);
    };
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        record(op);
      } else if (op === 1 && jobs.length > 0) {
        expect(jobs[0]).toBe(0);
      }
    }
  },
});`,
    [],
  ],
  [
    "empty-array-length-guard-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: () => {
    const jobs: Array<number> = [];
    if (jobs.length > 0) expect(jobs[0]).toBe(1);
  },
});`,
    [VACUOUS],
  ],
  [
    "loop-unmutated-array-length-guard-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
    }
  },
});`,
    [VACUOUS],
  ],
  [
    "loop-unreachable-push-length-guard-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (false) jobs.push(op);
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
    }
  },
});`,
    [VACUOUS],
  ],
  [
    "loop-shadowed-jobs-push-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        const jobs: Array<number> = [];
        jobs.push(op);
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
    }
  },
});`,
    [VACUOUS],
  ],
  [
    "loop-non-mutating-map-filter-length-guard-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      const a = jobs.filter((x) => x > 0);
      const b = jobs.map((x) => x + op);
      if (jobs.length > 0) expect(a.length + b.length).toBe(1);
    }
  },
});`,
    [VACUOUS],
  ],
  [
    "loop-roaming-unmutated-array-unresolved",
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
      if (op === 0) ext(h1());
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-unreachable-push-unresolved",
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
      if (op === 0) ext(h1());
      if (false) jobs.push(op);
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-shadowed-jobs-push-unresolved",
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
        const jobs: Array<number> = [];
        jobs.push(op);
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-zero-args-unresolved",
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
        jobs.push();
      } else if (op === 1 && jobs.length > 0) {
        expect(jobs[0]).toBe(0);
      }
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-open-spread-unresolved",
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
        jobs.push(...cmds);
      } else if (op === 1 && jobs.length > 0) {
        expect(jobs[0]).toBe(0);
      }
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-splice-delete-only-unresolved",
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
        jobs.splice(0, 1);
      } else if (op === 1 && jobs.length > 0) {
        expect(jobs[0]).toBe(0);
      }
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-splice-spread-start-unresolved",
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
        jobs.splice(...(cmds as [number, number]), 1);
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(0);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-length-reset-unresolved",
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
      jobs.push(op);
      jobs.length = 0;
      ext(h1());
      if (jobs.length > 0) expect(jobs[0]).toBe(0);
    }
  },
});`,
    [UNRESOLVED],
  ],
];
