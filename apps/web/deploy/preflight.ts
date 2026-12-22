import type { WorkerProps } from "@alchemy.run/cloudflare/Workers";
import {
  resolveWorkerDomain,
  shouldRecreateWorkerDomainAttachment,
  type ResolvedWorkerDomain,
} from "@alchemy.run/cloudflare/Workers/WorkerProvider";
import * as rulesets from "@distilled.cloud/cloudflare/rulesets";
import * as workers from "@distilled.cloud/cloudflare/workers";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as HttpClient from "effect/http/HttpClient";
import * as Predicate from "effect/Predicate";
import * as Record from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

export type RefusalCode =
  | "api-error"
  | "unexpected-shape"
  | "ownership-tag-missing"
  | "ownership-tag-conflict"
  | "traffic-split"
  | "domains-incomplete"
  | "domain-missing"
  | "domain-undeclared"
  | "domain-duplicate"
  | "domain-foreign"
  | "domain-previews-differ"
  | "domain-zone-differs"
  | "redirect-ruleset-missing"
  | "redirect-phase-shared"
  | "redirect-rule-missing"
  | "redirect-rule-extra"
  | "redirect-rule-differs"
  | "redirect-rule-disabled";

export interface Refusal {
  readonly code: RefusalCode;
  readonly detail: string;
}

export interface Target {
  readonly accountId: string;
  readonly stage: string;
  readonly stack: string;
  readonly id: string;
  readonly workerName: string;
  readonly domain: NonNullable<WorkerProps["domain"]>;
}

const VersionId = S.NonEmptyString.pipe(S.brand("VersionId"));
const ZoneId = S.NonEmptyString.pipe(S.brand("ZoneId"));
const encodeJson = S.encodeSync(S.fromJsonString(S.Unknown));

class WriteAttempted extends S.TaggedError<
  WriteAttempted,
  { readonly brand: unique symbol }
>()("WriteAttempted", {
  method: S.String,
}) {}

const Settings = S.Struct({ tags: S.Array(S.String) });

const Deployments = S.Struct({
  deployments: S.NonEmptyArray(
    S.Struct({
      id: S.NonEmptyString,
      createdOn: S.NonEmptyString,
      versions: S.NonEmptyArray(
        S.Struct({ versionId: VersionId, percentage: S.Finite })
      ),
    })
  ),
});

const Count = S.optionalKey(S.NullishOr(S.Finite));
const Cursor = S.optionalKey(S.NullishOr(S.String));

const Domains = S.Struct({
  result: S.Array(
    S.Struct({
      id: S.NonEmptyString,
      hostname: S.NonEmptyString,
      service: S.NonEmptyString,
      zoneId: ZoneId,
      zoneName: S.NonEmptyString,
      enabled: S.optionalKey(S.NullishOr(S.Boolean)),
      previewsEnabled: S.optionalKey(S.NullishOr(S.Boolean)),
    })
  ),
  resultInfo: S.optionalKey(
    S.NullishOr(
      S.Struct({
        count: Count,
        page: Count,
        totalCount: Count,
        totalPages: Count,
        cursor: Cursor,
        nextPageToken: Cursor,
        cursors: S.optionalKey(S.NullishOr(S.Struct({ after: Cursor }))),
      })
    )
  ),
});

const Entrypoint = S.Struct({
  rules: S.Array(
    S.Struct({
      id: S.NonEmptyString,
      action: S.NonEmptyString,
      description: S.optionalKey(S.NullishOr(S.String)),
      expression: S.optionalKey(S.NullishOr(S.String)),
      enabled: S.optionalKey(S.NullishOr(S.Boolean)),
      actionParameters: S.optionalKey(S.Unknown),
    })
  ),
});

const RedirectParameters = S.Struct({
  fromValue: S.Struct({
    statusCode: S.optionalKey(S.NullishOr(S.Finite)),
    preserveQueryString: S.optionalKey(S.NullishOr(S.Boolean)),
    targetUrl: S.Struct({
      expression: S.optionalKey(S.NullishOr(S.String)),
      value: S.optionalKey(S.NullishOr(S.String)),
    }),
  }),
});

type Domain = (typeof Domains.Type)["result"][number];
type Rule = (typeof Entrypoint.Type)["rules"][number];
type PageInfo = (typeof Domains.Type)["resultInfo"];

const refusal = (code: RefusalCode, detail: string): Refusal => ({
  code,
  detail,
});

const line = (label: string, value: unknown) => `${label} ${encodeJson(value)}`;

const describeFailure = (error: unknown) => {
  const tag =
    Predicate.hasProperty(error, "_tag") && Predicate.isString(error._tag)
      ? error._tag
      : "UnknownFailure";
  const status =
    Predicate.hasProperty(error, "status") && Predicate.isNumber(error.status)
      ? ` status ${error.status}`
      : "";
  const code =
    Predicate.hasProperty(error, "code") && Predicate.isNumber(error.code)
      ? ` code ${error.code}`
      : "";
  return `${tag}${status}${code}`;
};

const observe = <A, E, R, T>(
  operation: string,
  schema: S.Codec<T, unknown>,
  effect: Effect.Effect<A, E, R>
) =>
  effect.pipe(
    Effect.mapError((error) =>
      refusal("api-error", `${operation}: ${describeFailure(error)}`)
    ),
    Effect.flatMap((value) =>
      S.decodeUnknownEffect(schema)(value).pipe(
        Effect.mapError(() => refusal("unexpected-shape", operation))
      )
    ),
    Effect.result
  );

const readOnly = Effect.map(
  HttpClient.HttpClient,
  HttpClient.transform((response, request) =>
    request.method === "GET"
      ? response
      : Effect.die(WriteAttempted.make({ method: request.method }))
  )
);

const incompletePage = (info: PageInfo, seen: number) =>
  Predicate.isNotNullish(info) &&
  ((Predicate.isNumber(info.count) && info.count !== seen) ||
    (Predicate.isNumber(info.totalCount) && info.totalCount !== seen) ||
    (Predicate.isNumber(info.totalPages) && info.totalPages > 1) ||
    (Predicate.isNumber(info.page) && info.page > 1) ||
    Predicate.isTruthy(info.cursor) ||
    Predicate.isTruthy(info.nextPageToken) ||
    Predicate.isTruthy(info.cursors?.after));

const checkTags = (target: Target, tags: ReadonlyArray<string>) =>
  Arr.flatMap(
    [
      ["alchemy:stack:", target.stack],
      ["alchemy:stage:", target.stage],
      ["alchemy:id:", target.id],
    ] as const,
    ([prefix, value]) => [
      ...(Arr.contains(tags, `${prefix}${value}`)
        ? []
        : [refusal("ownership-tag-missing", `${prefix}${value}`)]),
      ...(Arr.some(
        tags,
        (tag) => Str.startsWith(prefix)(tag) && tag !== `${prefix}${value}`
      )
        ? [refusal("ownership-tag-conflict", prefix)]
        : []),
    ]
  );

const checkDomains = (
  declared: ResolvedWorkerDomain,
  workerName: string,
  domains: ReadonlyArray<Domain>
) => {
  const wanted = [declared.name, ...declared.aliases, ...declared.redirects];
  const pinned =
    Predicate.isObject(declared.zone) && "zoneId" in declared.zone
      ? declared.zone.zoneId
      : declared.zone;
  return [
    ...Arr.flatMap(wanted, (hostname) => {
      const { length } = Arr.filter(
        domains,
        (live) => live.hostname === hostname
      );
      if (length === 1) return [];
      const code = length === 0 ? "domain-missing" : "domain-duplicate";
      return [refusal(code, hostname)];
    }),
    ...Arr.flatMap(domains, ({ hostname, service, previewsEnabled, zoneId }) =>
      Arr.map(
        Arr.filter(
          [
            ["domain-undeclared", !Arr.contains(wanted, hostname)],
            ["domain-foreign", service !== workerName],
            [
              "domain-previews-differ",
              (previewsEnabled === true) !== (declared.previews === true),
            ],
            [
              "domain-zone-differs",
              shouldRecreateWorkerDomainAttachment(zoneId, pinned),
            ],
          ] as const,
          ([, refused]) => refused
        ),
        ([code]) => refusal(code, hostname)
      )
    ),
  ];
};

const redirectOf = (rule: Rule) =>
  Result.getOrUndefined(
    S.decodeUnknownResult(RedirectParameters)(rule.actionParameters)
  )?.fromValue;

const checkRedirect = (
  rule: Rule | undefined,
  hostname: string,
  canonical: string
) => {
  if (rule === undefined) return [refusal("redirect-rule-missing", hostname)];
  const value = redirectOf(rule);
  const matches =
    rule.action === "redirect" &&
    rule.expression === `http.host eq "${hostname}"` &&
    value?.statusCode === 301 &&
    value.preserveQueryString === true &&
    value.targetUrl.expression ===
      `concat("https://${canonical}", http.request.uri.path)`;
  return [
    ...(matches ? [] : [refusal("redirect-rule-differs", hostname)]),
    ...(rule.enabled === true
      ? []
      : [refusal("redirect-rule-disabled", hostname)]),
  ];
};

const inspectZone = Effect.fn("inspectZone")(function* (
  declared: ResolvedWorkerDomain,
  workerName: string,
  hosts: Arr.NonEmptyReadonlyArray<Domain>
) {
  const [{ zoneId, zoneName }] = hosts;
  const entrypoint = yield* rulesets
    .getPhasForZone({ zoneId, rulesetPhase: "http_request_dynamic_redirect" })
    .pipe(
      Effect.catchTag("RulesetNotFound", () => Effect.undefined),
      (effect) =>
        observe("zone redirect rules", S.UndefinedOr(Entrypoint), effect)
    );
  if (Result.isFailure(entrypoint))
    return { refusals: [entrypoint.failure], record: [] };
  if (entrypoint.success === undefined)
    return {
      refusals: [
        refusal(
          "redirect-ruleset-missing",
          `${zoneName}, absent or unreadable`
        ),
      ],
      record: [],
    };
  const { rules } = entrypoint.success;
  const prefix = `alchemy:worker:${workerName}:redirect:`;
  const owned = Arr.filter(rules, (rule) =>
    Str.startsWith(prefix)(rule.description ?? "")
  );
  return {
    refusals: [
      ...(rules.length > owned.length
        ? [
            refusal(
              "redirect-phase-shared",
              `${rules.length - owned.length} other rules in ${zoneName}`
            ),
          ]
        : []),
      ...(owned.length > hosts.length
        ? [refusal("redirect-rule-extra", `${owned.length} owned rules`)]
        : []),
      ...Arr.flatMap(hosts, ({ hostname }) =>
        checkRedirect(
          Arr.filter(
            owned,
            (rule) => rule.description === `${prefix}${hostname}`
          )[0],
          hostname,
          declared.name
        )
      ),
    ],
    record: Arr.map(owned, (rule) => {
      const value = redirectOf(rule);
      return line("redirect-rule", {
        zone: zoneName,
        position: rules.indexOf(rule) + 1,
        rulesInPhase: rules.length,
        description: rule.description,
        expression: rule.expression ?? null,
        action: rule.action,
        enabled: rule.enabled ?? null,
        statusCode: value?.statusCode ?? null,
        preserveQueryString: value?.preserveQueryString ?? null,
        targetExpression: value?.targetUrl.expression ?? null,
        targetValue: value?.targetUrl.value ?? null,
      });
    }),
  };
});

const inspectOwnership = Effect.fn("inspectOwnership")(function* (
  target: Target
) {
  const settings = yield* observe(
    "worker settings",
    Settings,
    workers.getScriptScriptAndVersionSetting({
      accountId: target.accountId,
      scriptName: target.workerName,
    })
  );
  if (Result.isFailure(settings))
    return { refusals: [settings.failure], record: [] };
  const { tags } = settings.success;
  return {
    refusals: checkTags(target, tags),
    record: [
      line("ownership-tags", Arr.filter(tags, Str.startsWith("alchemy:"))),
    ],
  };
});

const inspectTraffic = Effect.fn("inspectTraffic")(function* (target: Target) {
  const history = yield* observe(
    "worker deployments",
    Deployments,
    workers.listScriptDeployments({
      accountId: target.accountId,
      scriptName: target.workerName,
    })
  );
  if (Result.isFailure(history))
    return { refusals: [history.failure], record: [] };
  const [{ id, createdOn, versions }] = history.success.deployments;
  const whole = versions.length === 1 && versions[0].percentage === 100;
  return {
    refusals: whole
      ? []
      : [refusal("traffic-split", `${versions.length} active versions`)],
    record: [line("active-deployment", { id, createdOn, versions })],
  };
});

const inspectRouting = Effect.fn("inspectRouting")(function* (target: Target) {
  const { accountId, workerName } = target;
  const declared = yield* resolveWorkerDomain(target.domain);
  if (declared === undefined)
    return {
      refusals: [refusal("domain-missing", "no domain is declared")],
      record: [],
    };
  const listed = yield* observe(
    "worker domains",
    Domains,
    workers.listDomains({ accountId, service: workerName })
  );
  if (Result.isFailure(listed))
    return { refusals: [listed.failure], record: [] };
  const { result: domains, resultInfo } = listed.success;
  const redirecting = Arr.filter(domains, (live) =>
    Arr.contains(declared.redirects, live.hostname)
  );
  const zones = yield* Effect.forEach(
    Record.values(Arr.groupBy(redirecting, (live) => live.zoneId)),
    (hosts) => inspectZone(declared, workerName, hosts),
    { concurrency: 1 }
  );
  return {
    refusals: [
      ...(incompletePage(resultInfo, domains.length)
        ? [refusal("domains-incomplete", `${domains.length} returned`)]
        : []),
      ...checkDomains(declared, workerName, domains),
      ...Arr.flatMap(zones, (zone) => zone.refusals),
    ],
    record: [
      ...Arr.map(domains, (live) =>
        line("domain", {
          hostname: live.hostname,
          service: live.service,
          zone: live.zoneName,
          enabled: live.enabled ?? null,
          previewsEnabled: live.previewsEnabled ?? null,
        })
      ),
      ...Arr.flatMap(zones, (zone) => zone.record),
    ],
  };
});

export const preflight = (target: Target) =>
  Effect.all(
    [inspectOwnership(target), inspectTraffic(target), inspectRouting(target)],
    { concurrency: 1 }
  ).pipe(
    Effect.map((parts) => ({
      refusals: Arr.flatMap(
        parts,
        (part): ReadonlyArray<Refusal> => part.refusals
      ),
      record: Arr.flatMap(parts, (part): ReadonlyArray<string> => part.record),
    })),
    Effect.provideServiceEffect(HttpClient.HttpClient, readOnly)
  );
