import type { Worker } from "@alchemy.run/cloudflare/Workers";
import { fromApiToken } from "@distilled.cloud/cloudflare/Credentials";
import * as Retry from "@distilled.cloud/cloudflare/Retry";
import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as HttpClient from "effect/http/HttpClient";
import * as Layer from "effect/Layer";
import * as Redacted from "effect/Redacted";
import { MinimumLogLevel } from "effect/References";
import * as Result from "effect/Result";
import * as Str from "effect/String";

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
} from "../cloudflare-api.fake.ts";
import { preflight, type RefusalCode } from "../deploy-checks.ts";
import { site } from "../deploy-site.ts";

const STAGE = "prod";
export const WWW = "www.proofseam.com";
export const APEX = "proofseam.com";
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

export const foreignRule = {
  id: "foreign-rule",
  version: "1",
  last_updated: "2026-12-20T19:00:00Z",
  action: "redirect",
  enabled: false,
  description: "managed elsewhere",
  expression: "false",
};

export const clean: World = {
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

interface Mutation {
  readonly name: string;
  readonly code: RefusalCode;
  readonly change: (world: World) => World;
}

const mutant = (
  name: string,
  code: RefusalCode,
  change: (world: World) => World
): Mutation => ({ name, code, change });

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

export const mutations: ReadonlyArray<Mutation> = [
  mutant(
    "stack tag missing",
    "ownership-tag-missing",
    remapTags("alchemy:stack:proofseam-site", [])
  ),
  mutant(
    "stage tag differs",
    "ownership-tag-missing",
    remapTags("alchemy:stage:prod", ["alchemy:stage:production"])
  ),
  mutant(
    "id tag missing",
    "ownership-tag-missing",
    remapTags("alchemy:id:Website", [])
  ),
  mutant(
    "second stage tag",
    "ownership-tag-conflict",
    remapTags("alchemy:stage:prod", [
      "alchemy:stage:prod",
      "alchemy:stage:other",
    ])
  ),
  mutant("two active versions", "traffic-split", (world) => ({
    ...world,
    versions: [
      { version_id: "a", percentage: 50 },
      { version_id: "b", percentage: 50 },
    ],
  })),
  mutant("idle second version", "traffic-split", (world) => ({
    ...world,
    versions: [
      { version_id: "a", percentage: 100 },
      { version_id: "b", percentage: 0 },
    ],
  })),
  mutant("partial version", "traffic-split", (world) => ({
    ...world,
    versions: [{ version_id: "a", percentage: 90 }],
  })),
  mutant("more pages", "domains-incomplete", withInfo({ total_pages: 2 })),
  mutant("higher total", "domains-incomplete", withInfo({ total_count: 3 })),
  mutant("count mismatch", "domains-incomplete", withInfo({ count: 1 })),
  mutant("later page", "domains-incomplete", withInfo({ page: 2 })),
  mutant("cursor left", "domains-incomplete", withInfo({ cursor: "next" })),
  mutant(
    "nested cursor left",
    "domains-incomplete",
    withInfo({ cursors: { after: "next" } })
  ),
  mutant(
    "page token left",
    "domains-incomplete",
    withInfo({ next_page_token: "next" })
  ),
  mutant("www detached", "domain-missing", (world) => ({
    ...world,
    domains: Arr.filter(world.domains, (live) => live.hostname !== WWW),
  })),
  mutant("apex detached", "domain-missing", (world) => ({
    ...world,
    domains: Arr.filter(world.domains, (live) => live.hostname !== APEX),
  })),
  mutant("extra hostname", "domain-undeclared", (world) => ({
    ...world,
    domains: [...world.domains, domain("extra.proofseam.com")],
  })),
  mutant("repeated hostname", "domain-duplicate", (world) => ({
    ...world,
    domains: [...world.domains, domain(WWW)],
  })),
  mutant(
    "other worker",
    "domain-foreign",
    remapDomain(WWW, { service: "someone-else" })
  ),
  mutant(
    "www previews on",
    "domain-previews-differ",
    remapDomain(WWW, { previews_enabled: true })
  ),
  mutant(
    "apex previews on",
    "domain-previews-differ",
    remapDomain(APEX, { previews_enabled: true })
  ),
  mutant(
    "domain without zone",
    "unexpected-shape",
    remapDomain(WWW, { zone_id: null })
  ),
  mutant(
    "previews not boolean",
    "unexpected-shape",
    remapDomain(WWW, { previews_enabled: "yes" })
  ),
  mutant("no ruleset", "redirect-ruleset-missing", (world) => ({
    ...world,
    rules: undefined,
  })),
  mutant("no rules", "redirect-rule-missing", withRules()),
  mutant(
    "only a foreign rule",
    "redirect-rule-missing",
    withRules(redirect({ description: "manual" }))
  ),
  mutant(
    "shared phase before",
    "redirect-phase-shared",
    withRules(foreignRule, redirect())
  ),
  mutant(
    "shared phase after",
    "redirect-phase-shared",
    withRules(redirect(), { ...foreignRule, enabled: true })
  ),
  mutant(
    "shared phase without description",
    "redirect-phase-shared",
    withRules(redirect(), { ...foreignRule, description: null })
  ),
  mutant(
    "stale owned rule",
    "redirect-rule-extra",
    withRules(
      redirect(),
      redirect({ id: "stale", description: `${PREFIX}old.proofseam.com` })
    )
  ),
  mutant(
    "repeated owned rule",
    "redirect-rule-extra",
    withRules(redirect(), redirect({ id: "copy" }))
  ),
  mutant(
    "other action",
    "redirect-rule-differs",
    withRules(redirect({ action: "rewrite" }))
  ),
  mutant(
    "other expression",
    "redirect-rule-differs",
    withRules(redirect({ expression: "true" }))
  ),
  mutant(
    "temporary redirect",
    "redirect-rule-differs",
    withRules(redirect({}, { status_code: 302 }))
  ),
  mutant(
    "query dropped",
    "redirect-rule-differs",
    withRules(redirect({}, { preserve_query_string: false }))
  ),
  mutant(
    "other target",
    "redirect-rule-differs",
    withRules(
      redirect({}, { target_url: { value: "https://example.invalid" } })
    )
  ),
  mutant(
    "parameters absent",
    "redirect-rule-differs",
    withRules(redirect({ action_parameters: undefined }))
  ),
  mutant(
    "disabled",
    "redirect-rule-disabled",
    withRules(redirect({ enabled: false }))
  ),
  mutant(
    "enabled absent",
    "redirect-rule-disabled",
    withRules(redirect({ enabled: undefined }))
  ),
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

const loadDeployDeps = () =>
  Promise.all([
    import("@alchemy.run/cloudflare/CloudflareEnvironment"),
    import("@alchemy.run/cloudflare/Workers/WorkerProvider"),
    import("@effect/platform-node/NodeServices"),
    import("alchemy/AdoptPolicy"),
    import("alchemy/Provider"),
    import("alchemy/Stack"),
    import("alchemy/Stage"),
  ]);

const deploy = (
  world: World,
  faults: { readonly [K in Endpoint]?: Fault } = {}
) =>
  Effect.gen(function* () {
    const [
      { CloudflareEnvironment },
      { LiveWorkerProvider },
      NodeServices,
      { Unowned },
      { Provider },
      { Stack },
      { Stage },
    ] = yield* Effect.promise(loadDeployDeps);
    const { client, requests } = makeApi({ world, faults });
    const runtimeLayer = LiveWorkerProvider().pipe(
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
    return yield* Effect.gen(function* () {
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
          : yield* provider.read({
              ...identity,
              olds: props,
              output: undefined,
            });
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
    }).pipe(
      Effect.provide(runtimeLayer),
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

export const faults: ReadonlyArray<Fault> = [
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

export const endpoints = [
  "settings",
  "deployments",
  "domains",
  "rules",
] as const;

export const covered: Readonly<Record<RefusalCode, true>> = {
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

export const mismatches: ReadonlyArray<{
  readonly code: RefusalCode;
  readonly target: Partial<Parameters<typeof preflight>[0]>;
}> = [
  {
    code: "domain-zone-differs",
    target: { domain: { ...site.domain, zoneId: "other-zone" } },
  },
  {
    code: "domain-previews-differ",
    target: { domain: { ...site.domain, previews: true } },
  },
  { code: "ownership-tag-missing", target: { stage: "production" } },
];

export const deployPreflightOps = {
  domain,
  redirect,
  remapDomain,
  withRules,
  inspect,
  deploy,
  replyWith,
};
