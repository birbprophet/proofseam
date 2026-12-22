import { CloudflareEnvironment } from "@alchemy.run/cloudflare/CloudflareEnvironment";
import type { Worker } from "@alchemy.run/cloudflare/Workers";
import { LiveWorkerProvider } from "@alchemy.run/cloudflare/Workers/WorkerProvider";
import { fromApiToken } from "@distilled.cloud/cloudflare/Credentials";
import * as Retry from "@distilled.cloud/cloudflare/Retry";
import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import { Unowned } from "alchemy/AdoptPolicy";
import { Provider } from "alchemy/Provider";
import { Stack } from "alchemy/Stack";
import { Stage } from "alchemy/Stage";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as HttpClient from "effect/http/HttpClient";
import * as Layer from "effect/Layer";
import * as Record from "effect/Record";
import * as Redacted from "effect/Redacted";
import { MinimumLogLevel } from "effect/References";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { preflight, type RefusalCode } from "../deploy/preflight.ts";
import { site } from "../deploy/site.ts";
import {
  ACCOUNT,
  EMAIL,
  failure,
  makeApi,
  TOKEN,
  type Endpoint,
  type Fault,
  type Wire,
  type World,
} from "./cloudflare-api.ts";

const STAGE = "prod";
const WWW = "www.proofseam.com";
const APEX = "proofseam.com";
const PREFIX = "alchemy:worker:proofseam-site:redirect:";

const domain = (hostname: string, changes: Wire = {}) => ({
  id: `id-${hostname}`,
  cert_id: "cert-id",
  enabled: true,
  environment: "production",
  hostname,
  service: "proofseam-site",
  zone_id: "zone-id",
  zone_name: APEX,
  ...changes,
});

const redirect = (changes: Wire = {}, from: Wire = {}) => ({
  id: "rule-id",
  version: "1",
  last_updated: "2026-12-20T19:00:00Z",
  action: "redirect",
  enabled: true,
  description: `${PREFIX}${APEX}`,
  expression: `http.host eq "${APEX}"`,
  action_parameters: {
    from_value: {
      status_code: 301,
      preserve_query_string: true,
      target_url: {
        expression: `concat("https://${WWW}", http.request.uri.path)`,
      },
      ...from,
    },
  },
  ...changes,
});

const foreignRule = {
  id: "foreign-rule",
  version: "1",
  last_updated: "2026-12-20T19:00:00Z",
  action: "redirect",
  enabled: false,
  description: "managed elsewhere",
  expression: "false",
};

const clean: World = {
  tags: [
    "alchemy:stack:proofseam-site",
    "alchemy:stage:prod",
    "alchemy:id:Website",
  ],
  versions: [{ version_id: "version-id", percentage: 100 }],
  domains: [domain(WWW), domain(APEX)],
  resultInfo: undefined,
  rules: [redirect()],
};

type Mutation = readonly [
  name: string,
  code: RefusalCode,
  change: (world: World) => World,
];

const remapTags =
  (from: string, to: ReadonlyArray<string>) =>
  (world: World): World => ({
    ...world,
    tags: Arr.flatMap(world.tags, (tag) => (tag === from ? to : [tag])),
  });

const remapDomain =
  (hostname: string, changes: Wire) =>
  (world: World): World => ({
    ...world,
    domains: Arr.map(world.domains, (live) =>
      live.hostname === hostname ? { ...live, ...changes } : live
    ),
  });

const withRules =
  (...rules: ReadonlyArray<unknown>) =>
  (world: World): World => ({ ...world, rules });

const withInfo =
  (resultInfo: unknown) =>
  (world: World): World => ({ ...world, resultInfo });

const mutations: ReadonlyArray<Mutation> = [
  [
    "stack tag missing",
    "ownership-tag-missing",
    remapTags("alchemy:stack:proofseam-site", []),
  ],
  [
    "stage tag differs",
    "ownership-tag-missing",
    remapTags("alchemy:stage:prod", ["alchemy:stage:production"]),
  ],
  [
    "id tag missing",
    "ownership-tag-missing",
    remapTags("alchemy:id:Website", []),
  ],
  [
    "second stage tag",
    "ownership-tag-conflict",
    remapTags("alchemy:stage:prod", [
      "alchemy:stage:prod",
      "alchemy:stage:other",
    ]),
  ],
  [
    "two active versions",
    "traffic-split",
    (world) => ({
      ...world,
      versions: [
        { version_id: "a", percentage: 50 },
        { version_id: "b", percentage: 50 },
      ],
    }),
  ],
  [
    "idle second version",
    "traffic-split",
    (world) => ({
      ...world,
      versions: [
        { version_id: "a", percentage: 100 },
        { version_id: "b", percentage: 0 },
      ],
    }),
  ],
  [
    "partial version",
    "traffic-split",
    (world) => ({ ...world, versions: [{ version_id: "a", percentage: 90 }] }),
  ],
  ["more pages", "domains-incomplete", withInfo({ total_pages: 2 })],
  ["higher total", "domains-incomplete", withInfo({ total_count: 3 })],
  ["count mismatch", "domains-incomplete", withInfo({ count: 1 })],
  ["later page", "domains-incomplete", withInfo({ page: 2 })],
  ["cursor left", "domains-incomplete", withInfo({ cursor: "next" })],
  [
    "nested cursor left",
    "domains-incomplete",
    withInfo({ cursors: { after: "next" } }),
  ],
  [
    "page token left",
    "domains-incomplete",
    withInfo({ next_page_token: "next" }),
  ],
  [
    "www detached",
    "domain-missing",
    (world) => ({
      ...world,
      domains: Arr.filter(world.domains, (live) => live.hostname !== WWW),
    }),
  ],
  [
    "apex detached",
    "domain-missing",
    (world) => ({
      ...world,
      domains: Arr.filter(world.domains, (live) => live.hostname !== APEX),
    }),
  ],
  [
    "extra hostname",
    "domain-undeclared",
    (world) => ({
      ...world,
      domains: [...world.domains, domain("extra.proofseam.com")],
    }),
  ],
  [
    "repeated hostname",
    "domain-duplicate",
    (world) => ({ ...world, domains: [...world.domains, domain(WWW)] }),
  ],
  [
    "other worker",
    "domain-foreign",
    remapDomain(WWW, { service: "someone-else" }),
  ],
  [
    "www previews on",
    "domain-previews-differ",
    remapDomain(WWW, { previews_enabled: true }),
  ],
  [
    "apex previews on",
    "domain-previews-differ",
    remapDomain(APEX, { previews_enabled: true }),
  ],
  [
    "domain without zone",
    "unexpected-shape",
    remapDomain(WWW, { zone_id: null }),
  ],
  [
    "previews not boolean",
    "unexpected-shape",
    remapDomain(WWW, { previews_enabled: "yes" }),
  ],
  [
    "no ruleset",
    "redirect-ruleset-missing",
    (world) => ({ ...world, rules: undefined }),
  ],
  ["no rules", "redirect-rule-missing", withRules()],
  [
    "only a foreign rule",
    "redirect-rule-missing",
    withRules(redirect({ description: "manual" })),
  ],
  [
    "shared phase before",
    "redirect-phase-shared",
    withRules(foreignRule, redirect()),
  ],
  [
    "shared phase after",
    "redirect-phase-shared",
    withRules(redirect(), { ...foreignRule, enabled: true }),
  ],
  [
    "shared phase without description",
    "redirect-phase-shared",
    withRules(redirect(), { ...foreignRule, description: null }),
  ],
  [
    "stale owned rule",
    "redirect-rule-extra",
    withRules(
      redirect(),
      redirect({ id: "stale", description: `${PREFIX}old.proofseam.com` })
    ),
  ],
  [
    "repeated owned rule",
    "redirect-rule-extra",
    withRules(redirect(), redirect({ id: "copy" })),
  ],
  [
    "other action",
    "redirect-rule-differs",
    withRules(redirect({ action: "rewrite" })),
  ],
  [
    "other expression",
    "redirect-rule-differs",
    withRules(redirect({ expression: "true" })),
  ],
  [
    "temporary redirect",
    "redirect-rule-differs",
    withRules(redirect({}, { status_code: 302 })),
  ],
  [
    "query dropped",
    "redirect-rule-differs",
    withRules(redirect({}, { preserve_query_string: false })),
  ],
  [
    "other target",
    "redirect-rule-differs",
    withRules(
      redirect({}, { target_url: { value: "https://example.invalid" } })
    ),
  ],
  [
    "parameters absent",
    "redirect-rule-differs",
    withRules(redirect({ action_parameters: undefined })),
  ],
  [
    "disabled",
    "redirect-rule-disabled",
    withRules(redirect({ enabled: false })),
  ],
  [
    "enabled absent",
    "redirect-rule-disabled",
    withRules(redirect({ enabled: undefined })),
  ],
];

const token = Redacted.make(TOKEN);

const environment = (client: HttpClient.HttpClient) =>
  Layer.mergeAll(
    Layer.succeed(HttpClient.HttpClient, client),
    fromApiToken({ apiToken: token })
  );

const inspect = (
  world: World,
  faults: { readonly [K in Endpoint]?: Fault } = {},
  target: Partial<Parameters<typeof preflight>[0]> = {}
) =>
  Effect.gen(function* () {
    const api = makeApi({ world, faults });
    const report = yield* preflight({
      ...site,
      accountId: ACCOUNT,
      stage: STAGE,
      ...target,
    }).pipe(Retry.none, Effect.provide(environment(api.client)));
    assert.isAbove(api.requests.length, 0);
    assert.isTrue(Arr.every(api.requests, Str.startsWith("GET ")));
    const printed = JSON.stringify(report);
    for (const hidden of [ACCOUNT, TOKEN, EMAIL])
      assert.isFalse(Str.includes(hidden)(printed));
    return { ...report, codes: Arr.map(report.refusals, (r) => r.code) };
  });

const runtime = (client: HttpClient.HttpClient) =>
  LiveWorkerProvider().pipe(
    Layer.provideMerge(
      Layer.mergeAll(
        environment(client),
        Layer.succeed(
          CloudflareEnvironment,
          Effect.succeed({
            type: "apiToken",
            apiToken: token,
            accountId: ACCOUNT,
            source: { type: "env" },
          })
        ),
        Layer.succeed(Stack, {
          name: site.stack,
          stage: STAGE,
          resources: {},
          bindings: {},
          actions: {},
        }),
        Layer.succeed(Stage, STAGE),
        NodeServices.layer
      )
    )
  );

const applyWith = (requests: ReadonlyArray<string>) =>
  Effect.gen(function* () {
    const provider = yield* Provider<Worker>("Cloudflare.Worker");
    const props = {
      name: site.workerName,
      script: "export default { fetch: () => new Response() };",
      workersDev: false,
      domain: site.domain,
    };
    const identity = { id: site.id, fqn: site.id, instanceId: "instance" };
    const live =
      provider.read === undefined
        ? undefined
        : yield* provider.read({ ...identity, olds: props, output: undefined });
    const applied = yield* provider
      .reconcile({
        ...identity,
        news: props,
        olds: undefined,
        output: undefined,
        session: { note: () => Effect.void },
        bindings: [],
      })
      .pipe(Effect.timeout("10 seconds"), Effect.result);
    return {
      owned: live !== undefined && !Unowned.is(live),
      applied: Result.isSuccess(applied),
      writes: Arr.filter(
        requests,
        (request) =>
          !Str.startsWith("GET ")(request) &&
          /\/workers\/domains|\/rulesets/.test(request)
      ),
    };
  });

const deploy = (
  world: World,
  faults: { readonly [K in Endpoint]?: Fault } = {}
) =>
  Effect.suspend(() => {
    const { client, requests } = makeApi({ world, faults });
    return applyWith(requests).pipe(
      Effect.provide(runtime(client)),
      Effect.provideService(MinimumLogLevel, "None")
    );
  });

const replyWith = (status: number, body: string): Fault => ({
  kind: "reply",
  status,
  body,
});

const ok = (result: string) =>
  replyWith(
    200,
    `{"success":true,"errors":[],"messages":[],"result":${result}}`
  );

const faults: ReadonlyArray<Fault> = [
  { kind: "network" },
  replyWith(403, failure({ code: 10000, message: `denied for ${ACCOUNT}` })),
  replyWith(403, failure({ code: 9109, message: "Unauthorized" })),
  replyWith(400, failure({ code: 7003, message: `no route for ${ACCOUNT}` })),
  replyWith(429, failure({ code: 971, message: "slow down" })),
  replyWith(500, "upstream failure"),
  replyWith(200, failure({ code: 10013, message: "unknown error" })),
  replyWith(200, "<html>not json</html>"),
  ok("null"),
  ok("{}"),
  ok("[{}]"),
  ok('"text"'),
];

const endpoints = ["settings", "deployments", "domains", "rules"] as const;

const covered: Readonly<Record<RefusalCode, true>> = {
  "api-error": true,
  "unexpected-shape": true,
  "ownership-tag-missing": true,
  "ownership-tag-conflict": true,
  "traffic-split": true,
  "domains-incomplete": true,
  "domain-missing": true,
  "domain-undeclared": true,
  "domain-duplicate": true,
  "domain-foreign": true,
  "domain-previews-differ": true,
  "domain-zone-differs": true,
  "redirect-ruleset-missing": true,
  "redirect-phase-shared": true,
  "redirect-rule-missing": true,
  "redirect-rule-extra": true,
  "redirect-rule-differs": true,
  "redirect-rule-disabled": true,
};

describe("deploy preflight MBT oracle", () => {
  it.effect("accepts matching state and refuses each generated mutation", () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x0de9_10ad,
        runs: 200,
        gen: (t) => {
          const previews = t.pick([false, null, undefined]);
          const domains = [
            domain(WWW, { previews_enabled: previews }),
            domain(APEX, { previews_enabled: previews }),
          ];
          const world: World = {
            tags: [...clean.tags, `team:${t.int(0, 9)}`],
            versions: clean.versions,
            domains: t.int(0, 1) === 0 ? domains : Arr.reverse(domains),
            resultInfo: t.pick([
              undefined,
              null,
              {},
              { count: 2, page: 1, total_count: 2, total_pages: 1 },
            ]),
            rules: clean.rules,
          };
          return { world, mutation: t.pick(mutations) };
        },
        prop: ({ world, mutation }) =>
          Effect.gen(function* () {
            const accepted = yield* inspect(world);
            assert.deepStrictEqual(accepted.refusals, []);
            assert.strictEqual(accepted.record.length, 5);
            if (mutation === undefined) return;
            const [name, code, change] = mutation;
            const refused = yield* inspect(change(world));
            assert.include(refused.codes, code, name);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed");
    })
  );

  it.effect("refuses every mutation, fault, and declaration mismatch", () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      for (const [name, code, change] of mutations) {
        const { codes } = yield* inspect(change(clean));
        assert.include(codes, code, name);
        for (const found of codes) seen.add(found);
      }
      for (const endpoint of endpoints)
        for (const fault of faults) {
          const { codes } = yield* inspect(clean, { [endpoint]: fault });
          assert.isTrue(
            Arr.some(
              codes,
              (code) => code === "api-error" || code === "unexpected-shape"
            ),
            `${endpoint} ${JSON.stringify(fault)}`
          );
          for (const found of codes) seen.add(found);
        }
      const pinned = yield* inspect(
        clean,
        {},
        { domain: { ...site.domain, zoneId: "other-zone" } }
      );
      assert.include(pinned.codes, "domain-zone-differs");
      const previews = yield* inspect(
        clean,
        {},
        { domain: { ...site.domain, previews: true } }
      );
      assert.include(previews.codes, "domain-previews-differ");
      const stage = yield* inspect(clean, {}, { stage: "production" });
      assert.include(stage.codes, "ownership-tag-missing");
      for (const { codes } of [pinned, previews, stage])
        for (const found of codes) seen.add(found);
      assert.sameMembers([...seen], Record.keys(covered));
    })
  );

  it.live(
    "agrees with the installed provider on accepted and mutated states",
    () =>
      Effect.gen(function* () {
        const accepted: ReadonlyArray<World> = [
          clean,
          { ...clean, domains: Arr.reverse(clean.domains) },
          ...Arr.map([false, null], (previews_enabled) => ({
            ...clean,
            domains: Arr.map(clean.domains, (live) => ({
              ...live,
              previews_enabled,
            })),
          })),
        ];
        for (const world of accepted) {
          const { refusals } = yield* inspect(world);
          assert.deepStrictEqual(refusals, []);
          const settled = yield* deploy(world);
          assert.deepStrictEqual(settled, {
            owned: true,
            applied: true,
            writes: [],
          });
        }
        for (const [name, , change] of mutations) {
          const world = change(clean);
          const { codes } = yield* inspect(world);
          const outcome = yield* deploy(world);
          const safe =
            outcome.owned && outcome.applied && outcome.writes.length === 0;
          assert.isTrue(safe || codes.length > 0, name);
        }
        for (const hostname of [WWW, APEX]) {
          const world = remapDomain(hostname, { previews_enabled: true })(
            clean
          );
          const { writes } = yield* deploy(world);
          assert.isTrue(
            Arr.some(
              writes,
              (request) =>
                Str.startsWith("DELETE ")(request) &&
                Str.endsWith(`/id-${hostname}`)(request)
            )
          );
        }
        const shared = withRules(redirect(), foreignRule)(clean);
        const { refusals } = yield* inspect(shared);
        assert.deepStrictEqual(
          Arr.map(refusals, (found) => found.code),
          ["redirect-phase-shared"]
        );
        const replaced = yield* deploy(shared, {
          rules: replyWith(
            403,
            failure({ code: 10001, message: "Method not allowed for token" })
          ),
        });
        assert.isTrue(
          Arr.some(
            replaced.writes,
            (request) =>
              Str.startsWith("PUT ")(request) &&
              Str.endsWith("/entrypoint")(request)
          )
        );
        const disabled = yield* deploy(
          withRules(redirect({ enabled: false }))(clean)
        );
        assert.deepStrictEqual(disabled.writes, []);
      }),
    60_000
  );
});
