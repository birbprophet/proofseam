import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { evaluateBoundaryGate } from "../boundary-gate.ts";
import { putFile, withConsumer } from "../consumer-harness.fake.ts";
import {
  allow,
  ambient,
  origins,
  unresolved,
  unsafe,
} from "./fixtures.fake.ts";

export const runValueHistories = (seed: number) =>
  withConsumer((cwd) =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed,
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
  );

export const runGeneratedOrigins = (seed: number) =>
  withConsumer((cwd) =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed,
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
            row(`function spreadObj(){const ${global}={...ext};${use}}`, code);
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
                A.map(result.success.diagnostics, (d) => [d.line ?? 0, d.code]),
                expected,
                source
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
  );
