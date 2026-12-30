import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Num from "effect/Number";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { evaluateBoundaryGate } from "./boundary-gate.ts";
import { putFile, withConsumer } from "./consumer-harness.fake.ts";

const unsafe = "PROOFSEAM_UNSAFE_CODE";
const ambient = "PROOFSEAM_NONDETERMINISM";
const unresolved = "PROOFSEAM_UNVERIFIED_DEPENDENCY";
const allow = [
  "effect",
  "effect/Effect",
  "effect/ManagedRuntime",
  "node:module",
  "node:process",
];
const runners = [
  "runSync",
  "runSyncExit",
  "runPromise",
  "runPromiseExit",
  "runCallback",
  "runFork",
  "runForkWith",
];
const sources = ["eval", "require", "createRequire", "getBuiltinModule"];
const roots = ["self", "global", "window", "globalThis"];

it.live(
  "boundary verdicts follow the origin of a value through generated bindings and scopes",
  () =>
    withConsumer((cwd) =>
      Effect.gen(function* () {
        const check = (source: string, expected: string) => {
          putFile(cwd)("case.ts", source);
          const result = evaluateBoundaryGate({
            cwd,
            roots: ["case.ts"],
            seamDependencies: { ["require"]: true, allow },
          });
          assert.isTrue(Result.isSuccess(result), source);
          if (Result.isSuccess(result)) {
            assert.strictEqual(
              result.success.accepted,
              expected === "",
              source
            );
            assert.deepStrictEqual(
              A.dedupe(A.map(result.success.diagnostics, (d) => d.code)),
              expected ? [expected] : [],
              source
            );
          }
        };
        const verdict = yield* checkTape({
          seed: 0x161_001,
          runs: 600,
          gen: (t) => ({
            root: t.pick(roots) ?? "global",
            key: t.pick(sources) ?? "eval",
            run: t.pick(runners) ?? "runSync",
            shape: t.int(0, 23),
            depth: t.int(0, 3),
            index: t.int(1, 99),
          }),
          prop: ({ root, key, run, shape, depth, index }) =>
            Effect.sync(() => {
              const alias = `v${index}`;
              const access = `${alias}.${key}`;
              const cases = [
                [
                  "",
                  `const ${alias}=${root};`,
                  access,
                  `{const ${alias}={};${access}}`,
                  unsafe,
                ],
                [
                  "",
                  `const ${alias}=${root};`,
                  `const {${key}:read}=${alias}`,
                  "const read=0",
                  unsafe,
                ],
                [
                  "",
                  "",
                  `function read(x=${root}.${key}){}`,
                  `function read(${root},x=${root}.${key}){}`,
                  unsafe,
                ],
                [
                  'import * as X from "effect"',
                  "const {Effect:E}=X;",
                  `E.${run}(x)`,
                  `function f(E){E.${run}(x)}`,
                  ambient,
                ],
                [
                  'import {Effect as E} from "effect"',
                  'const K="run";',
                  `E[K+"${Str.slice(3)(run)}"]`,
                  "E.succeed",
                  ambient,
                ],
                [
                  `import {${run} as go} from "effect/Effect"`,
                  "",
                  "go(x)",
                  "",
                  ambient,
                ],
                [
                  'import * as M from "effect/ManagedRuntime"',
                  "",
                  "M.make(x)",
                  "",
                  ambient,
                ],
                [
                  "",
                  "const f=()=>0;",
                  "f.constructor('')",
                  "class C {constructor(){}}",
                  unsafe,
                ],
                [
                  "",
                  "const R=Reflect;",
                  "R.construct(Function,[])",
                  "R.construct(Map,[])",
                  unsafe,
                ],
                [
                  "",
                  "const {apply:a}=Reflect;",
                  "a(Function,null,[])",
                  "a(Boolean,null,[])",
                  unsafe,
                ],
                [
                  "",
                  "const D=Date;",
                  "new D(...xs,...ys)",
                  "new D(1,...xs)",
                  ambient,
                ],
                [
                  "",
                  "",
                  "require(x)",
                  "function require(){} require(x)",
                  unsafe,
                ],
                [
                  'import * as E from "effect/Effect"',
                  "",
                  "E[k](x)",
                  "type Effect = {}",
                  unresolved,
                ],
                [
                  'import * as M from "node:module"',
                  "const m=M;",
                  "m.createRequire",
                  "m.isBuiltin",
                  unsafe,
                ],
                [
                  "",
                  "",
                  `const ${alias}=${root};${alias}["${key}"]`,
                  `function f(${root}){${root}["${key}"]}`,
                  unsafe,
                ],
                [
                  "",
                  "",
                  `function read(x=${root}){x.${key}}`,
                  `function read(x={}){x.${key}}`,
                  unsafe,
                ],
                [
                  "",
                  "",
                  `let x; x=${root};x.${key}`,
                  `let x; x={};x.${key}`,
                  unsafe,
                ],
                [
                  "",
                  "",
                  `function f({x=${root}}){x.${key}}`,
                  `function f({x={}}){x.${key}}`,
                  unsafe,
                ],
                [
                  "",
                  "",
                  `function f(x){x.constructor("1")}`,
                  "class A { constructor(){} }",
                  unresolved,
                ],
                [
                  "",
                  "",
                  `import {getBuiltinModule as read} from "node:process"`,
                  `import type {getBuiltinModule as read} from "node:process"`,
                  unsafe,
                ],
                [
                  "",
                  "",
                  `export {${run} as go} from "effect/Effect"`,
                  `export {succeed as go} from "effect/Effect"`,
                  ambient,
                ],
                [
                  "",
                  "",
                  `import {ManagedRuntime as M} from "effect"`,
                  `import type {ManagedRuntime as M} from "effect"`,
                  ambient,
                ],
                [
                  "",
                  "",
                  `import E from "effect/Effect"; E.${run}(x)`,
                  `import E from "effect/Effect"; {const E={};E.${run}(x)}`,
                  ambient,
                ],
                ["", "", `const a=${root};a[k]`, `const a={};a[k]`, unsafe],
              ] as const;
              const [imports, setup, use, control, code] =
                cases[shape] ?? cases[0];
              const program = (body: string, active: boolean) =>
                Num.between(shape, { minimum: 19, maximum: 22 })
                  ? body
                  : `${active || (shape !== 5 && shape !== 6) ? imports : ""};${Str.repeat(depth)("{")}${setup}${body}${Str.repeat(depth)("}")}`;
              check(program(use, true), code);
              if (shape === 19) {
                check(
                  `const ${alias}=process;${alias}.getBuiltinModule("node:path")`,
                  unsafe
                );
                check(
                  `const ${alias}={getBuiltinModule:()=>0};${alias}.getBuiltinModule()`,
                  ""
                );
              }
              check(
                program(control, false),
                shape === 2 || shape === 14 || shape === 19 ? unsafe : ""
              );
              if (shape === 2 || shape === 14)
                check(
                  program(`{const ${root}={};${root}["${key}"]}`, false),
                  ""
                );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    )
);

it.live(
  "boundary decisions distinguish stable literals from injected and mutable values",
  () =>
    withConsumer((cwd) =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x170_003,
          runs: 200,
          gen: (t) => ({
            id: t.int(0, 100),
            value: t.int(0, 2024),
            depth: t.int(0, 3),
          }),
          prop: ({ id, value, depth }) =>
            Effect.sync(() => {
              const x = `item${id}`;
              const check = (
                body: string,
                expected:
                  | typeof unsafe
                  | typeof ambient
                  | typeof unresolved
                  | ""
              ) => {
                const source = `${Str.repeat(depth)("{")}${body}${Str.repeat(depth)("}")}`;
                putFile(cwd)("sample.ts", source);
                const result = evaluateBoundaryGate({
                  cwd,
                  roots: ["sample.ts"],
                  seamDependencies: { ["require"]: true, allow },
                });
                assert.isTrue(Result.isSuccess(result), source);
                if (Result.isSuccess(result)) {
                  assert.strictEqual(
                    result.success.accepted,
                    expected === "",
                    source
                  );
                  assert.deepStrictEqual(
                    A.map(result.success.diagnostics, (d) => [d.line, d.code]),
                    expected ? [[1, expected]] : [],
                    source
                  );
                }
              };
              check(
                `const ${x}=()=>0; const o={constructor:${x}};o.constructor()`,
                ""
              );
              check(
                `const o={constructor(){return ${value}}};const {constructor:method}=o;method()`,
                ""
              );
              check(
                `const ${x}={constructor:()=>0};${x}.constructor=external;${x}.constructor()`,
                unresolved
              );
              check(`new Date(...[...[...${x}],0] as const)`, "");
              check(`new Date(..."epoch")`, "");
              const tuple = `const ${x}: [number] = [${value}];`;
              check(`new Date(...[${value}])`, "");
              check(`${tuple}new Date(...${x})`, "");
              check(`${tuple}const a=${x};new Date(...xs,...[...a])`, "");
              check(`new Date(...(flag ? [${value}] : [2024,0,1]))`, "");
              check(`new Date(...(flag ? [${value}] : []))`, ambient);
              check(`new Date(...[],...xs)`, ambient);
              check(`${tuple}const a=${x};{a.pop()}new Date(...${x})`, ambient);
              check(`${tuple}{const ${x}=xs;new Date(...${x})}`, ambient);
              check(
                `const ${x}={constructor:()=>${value}};${x}.constructor()`,
                ""
              );
              check(
                `const ${x}={constructor(){return ${value}}};${x}["constructor"]()`,
                ""
              );
              check(
                `const ${x}={constructor:()=>${value}, ...extra};${x}.constructor()`,
                unresolved
              );
              check(
                `function make<T>(${x}:{constructor:new()=>T}){return new ${x}.constructor()}`,
                unresolved
              );
              check(
                `class C {constructor(){} name(){return this.constructor.name}}`,
                ""
              );
              check(
                `function f(crypto: Crypto){crypto.getRandomValues(new Uint8Array(${value}))}`,
                ambient
              );
              check(
                'function f(require){return require.resolve("pkg")}',
                unsafe
              );
              const imported =
                'import {createRequire as make} from "node:module";\n';
              putFile(cwd)(
                "loader.ts",
                `${imported}const require=make(import.meta.url);\nrequire("node:http");`
              );
              const loader = evaluateBoundaryGate({
                cwd,
                roots: ["loader.ts"],
                seamDependencies: { ["require"]: true, allow },
              });
              assert.isTrue(Result.isSuccess(loader));
              if (Result.isSuccess(loader)) {
                assert.deepStrictEqual(
                  A.map(loader.success.diagnostics, (d) => d.line ?? 0),
                  [1, 2, 3]
                );
                assert.deepStrictEqual(
                  A.map(loader.success.diagnostics, (d) => d.code),
                  [unsafe, unsafe, unsafe]
                );
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    )
);

it.live("value histories retain facts exactly until a mutation or escape", () =>
  withConsumer((cwd) =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x170_005,
        runs: 250,
        gen: (t) => ({
          depth: t.int(1, 5),
          reverse: t.int(0, 1),
          key: t.pick(["k", '"constructor"', '"con"+"structor"']) ?? "k",
          read: t.pick(["length", "element", "both"]) ?? "both",
          alias: t.int(0, 1),
          direct: t.int(0, 1),
        }),
        prop: ({ depth, reverse, key, read, alias, direct }) =>
          Effect.sync(() => {
            const lines: Array<string> = [];
            const expected: Array<readonly [number, string]> = [];
            for (const tuple of [true, false]) {
              const known = tuple ? "[1]" : "{id:1,[k]:()=>3}";
              const element = read === "length" ? ".length" : "[0]";
              const inspect = tuple ? element : ".id";
              const unknown = tuple ? "[]" : "injected";
              const value = tuple ? "[2]" : "{constructor:()=>1}";
              const use = tuple
                ? "new Date(...(flag?a:b))"
                : "(flag?a:b).constructor()";
              lines.push(
                `{const k="constructor",a=${known},b=${value};${use}}`
              );
              lines.push(
                `{const k="constructor",a=${known},b=${unknown};${use}}`
              );
              expected.push([lines.length, tuple ? ambient : unresolved]);
              if (!tuple) {
                lines.push(
                  "{const a={get id(){this.constructor=other;return 1},constructor:()=>1};const n=a.id;a.constructor()}"
                );
                expected.push([lines.length, unresolved]);
              }
              const changes = [
                "",
                tuple ? "z.length=0" : "z.constructor=other",
                tuple ? "delete z[0]" : "delete z.constructor",
                "consume(z)",
                "const stored={z}",
                "container[0]=z",
                "z[method]()",
                "z.other()",
                "let mutable=z",
              ];
              for (const change of changes) {
                for (const complete of [true, false]) {
                  const other = complete ? known : unknown;
                  let body = `const k="constructor",a=${known},b=${other};`;
                  let ref = reverse === 1 ? "(flag?b:a)" : "(flag?a:b)";
                  for (let i = 0; i < depth; i += 1) {
                    body += `const x${i}=${ref};const r${i}=x${i}${inspect};`;
                    ref = `x${i}`;
                  }
                  if (tuple && read === "both")
                    body += `const size=${ref}.length;`;
                  body += `const z=${ref};${change};`;
                  const target = direct === 1 && complete ? "a" : ref;
                  const call = `${target}[${key}]`;
                  const invoke =
                    alias === 1 ? `const c=${call};c()` : `${call}()`;
                  body += tuple ? `new Date(...${target})` : invoke;
                  lines.push(`{${body}}`);
                  if (!complete || change !== "")
                    expected.push([lines.length, tuple ? ambient : unresolved]);
                }
              }
            }
            const source = A.join("\n")(lines);
            putFile(cwd)("history.ts", source);
            const result = evaluateBoundaryGate({
              cwd,
              roots: ["history.ts"],
              seamDependencies: { ["require"]: true, allow },
            });
            assert.isTrue(Result.isSuccess(result), source);
            if (Result.isSuccess(result))
              assert.deepStrictEqual(
                A.map(result.success.diagnostics, (d) => [d.line ?? 0, d.code]),
                expected,
                source
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
  )
);

const origins = [
  ["Date", "new Date()", ambient],
  ["Math", "Math.random()", ambient],
  ["process", "process.env", ambient],
  ["performance", "performance.now()", ambient],
  ["Function", "Function('')", unsafe],
  ["require", "require('lib')", unsafe],
] as const;

it.live(
  "generated origins retain ambient findings and check each possible runtime target",
  () =>
    withConsumer((cwd) =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x170_007,
          runs: 300,
          gen: (t) => ({
            width: t.pick([32, 64]) ?? 32,
            origin: t.pick(origins) ?? origins[0],
            module:
              t.pick(["effect/Effect", "effect/ManagedRuntime", "effect"]) ??
              "effect",
            prefix: t.pick(["", "node:"]) ?? "",
            namespace: t.int(0, 1),
            condition: t.int(0, 1),
            index: t.int(0, 1000),
          }),
          prop: ({
            width,
            origin,
            module,
            prefix,
            namespace,
            condition,
            index,
          }) =>
            Effect.sync(() => {
              const api = `${prefix}perf_hooks`;
              const cryptoMod = `${prefix}crypto`;
              const processMod = `${prefix}process`;
              const alias = `v${index}`;
              const lines: Array<string> = [];
              const expected: Array<readonly [number, string]> = [];
              const row = (source: string, ...codes: ReadonlyArray<string>) => {
                lines.push(source);
                for (const c of codes) if (c) expected.push([lines.length, c]);
              };
              const [global, use, code] = origin;
              row(`import {performance as ${alias}} from "${api}";`);
              row(`${alias}.now();`, ambient);
              row(`import {webcrypto as wc${index}} from "${cryptoMod}";`);
              row(`wc${index}.getRandomValues(buf);`, ambient);
              row(
                `import {randomBytes as rb${index}} from "${cryptoMod}";`,
                ambient
              );
              row(
                `export *${namespace === 1 ? " as Runtime" : ""} from "${module}";`,
                ambient
              );
              row(`export type * from "${module}";`);
              row('export * as builtins from "node:module";', unsafe);
              row(`export * from "${processMod}";`, unsafe, ambient);
              row(`export * from "${cryptoMod}";`, ambient);
              row(`function pending(){var ${global};${use}}`, code);
              row(`function supplied(${global}){${use}}`, code);
              row(`function unknown(){const ${global}=read();${use}}`, code);
              row(`function known(){const ${global}=()=>0;${use}}`);
              row(`function hoisted(){{var ${global}=()=>0;}${use}}`);
              row(
                `function hoistedCall(){run();var ${global}=()=>0;function run(){return ${use}}}`,
                code
              );
              row(
                `function loopOf(){let ${global}=()=>0;for(${global} of xs)${use}}`,
                code
              );
              row(
                `function loopIn(){let ${global}=()=>0;for(${global} in xs)${use}}`,
                code
              );
              row(
                `{let f=()=>0;for(f of xs){}const o={constructor:f};o.constructor()}`,
                unresolved
              );
              row(
                `{let f=()=>0;for(f in xs){}const o={constructor:f};o.constructor()}`,
                unresolved
              );
              row(
                `function spreadObj(){const ${global}={...ext};${use}}`,
                code
              );
              row(
                `function protoObj(){const ${global}={__proto__:ext};${use}}`,
                code
              );
              row(
                `function callArg2(){function ${global}(){};install(1,${global});${use}}`,
                code
              );
              row(
                `function memberWriteObj(){const ${global}={};${global}.x=ext;${use}}`,
                code
              );
              row(
                `function memberWriteFn(){const ${global}=()=>0;${global}.x=ext;${use}}`,
                code
              );
              row(
                `function conditional(){if(flag){var ${global}=()=>0;}${use}}`,
                code
              );
              row(`function maybe(){if(flag)var ${global}=()=>0;${use}}`, code);
              row(`function early(){${use};var ${global}=()=>0}`, code);
              row(`{const {a=Date.now()}=obj;}`, ambient);
              row(`{let [a=Math.random()]=arr;}`, ambient);
              row(`{var {a=1.5}=obj;}`, "PROOFSEAM_FLOAT_ARITHMETIC");
              row(`{const a=[${index}];const {b=new Date(...a)}=obj;}`);
              row(`{const {ignored,...rest}=globalThis;rest.eval('')}`, unsafe);
              row(
                `{const b2=flag?"a":"b",b4=b2+b2,b8=b4+b4,b16=b8+b8;(()=>0)[b16+b2]()}`,
                unresolved
              );
              row(
                `{const s="${Str.repeat(600)("a")}";(()=>0)[s+s]()}`,
                unresolved
              );
              row(
                `{const r=other || Reflect;r.construct(Float${width}Array,[${index}])}`,
                "PROOFSEAM_FLOAT_ARITHMETIC"
              );
              row(
                `{const k="con";const f=()=>0;f[\`\${k}structor\`]('')}`,
                unsafe
              );
              row("function resolver(require){const local=require;", unsafe);
              row("local.resolve('pkg')}", unsafe);
              row(
                `{const prefix=flag?"con":"alt";(()=>1)[prefix+"structor"]("")}`,
                unsafe
              );
              row(
                '{const prefix=flag?"con":"alt";(()=>1)[`${prefix}structor`]("")}',
                unsafe
              );
              row("{const a=[0],b=[1];Reflect.construct(Date,flag?a:b)}");
              const alternative = condition === 1 ? "constructor" : "safe";
              row(
                `{let k="${alternative}";k="constructor";(()=>0)[k]('')}`,
                unsafe
              );
              row(
                `{const f=()=>0;f[flag?"constructor":"${alternative}"]('')}`,
                unsafe
              );
              row(`{const f=()=>0;f[flag?"safe":"other"]('')}`);
              row(
                `{const R=Reflect;const args=[${index}];R.construct(Date,args)}`
              );
              row(`{const R=Reflect;R.construct(Date,[${index}])}`);
              row(
                `{const R=Reflect;R.construct(Date,flag?[]:[${index}])}`,
                ambient
              );
              row(`{const R=Reflect;R.construct(Date,args)}`, ambient);
              const source = A.join("\n")(lines);
              putFile(cwd)("origin.ts", source);
              const result = evaluateBoundaryGate({
                cwd,
                roots: ["origin.ts"],
                seamDependencies: {
                  ["require"]: true,
                  allow: [...allow, api, cryptoMod, processMod],
                },
              });
              assert.isTrue(Result.isSuccess(result), source);
              if (Result.isSuccess(result))
                assert.deepStrictEqual(
                  A.map(result.success.diagnostics, (d) => [
                    d.line ?? 0,
                    d.code,
                  ]),
                  expected,
                  source
                );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    )
);
