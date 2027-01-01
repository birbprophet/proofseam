import * as Effect from "effect/Effect";
import * as HttpClient from "effect/http/HttpClient";
import * as HttpClientError from "effect/http/HttpClientError";
import type { HttpClientRequest } from "effect/http/HttpClientRequest";
import * as HttpClientResponse from "effect/http/HttpClientResponse";
import * as Str from "effect/String";

export const ACCOUNT = "0123456789abcdef0123456789abcdef";
export const TOKEN = "test-token-never-printed";
export const EMAIL = "author@example.invalid";

export type WireValue =
  | undefined
  | null
  | boolean
  | number
  | string
  | ReadonlyArray<WireValue>
  | { readonly [key: string]: WireValue };

export type Wire = Readonly<Record<string, WireValue>>;

interface LiveDomain {
  readonly [key: string]: WireValue;
  readonly hostname: string;
}

export interface World {
  readonly tags: ReadonlyArray<string>;
  readonly versions: ReadonlyArray<{
    readonly version_id: string;
    readonly percentage: number;
  }>;
  readonly domains: ReadonlyArray<LiveDomain>;
  readonly resultInfo: unknown;
  readonly rules: ReadonlyArray<unknown> | undefined;
}

export type Endpoint = "settings" | "deployments" | "domains" | "rules";

export type Fault =
  | { readonly kind: "network" }
  | {
      readonly kind: "reply";
      readonly status: number;
      readonly body: string;
    };

const endpointOf = (path: string): Endpoint | undefined => {
  if (Str.endsWith("/settings")(path)) return "settings";
  if (Str.endsWith("/deployments")(path)) return "deployments";
  if (Str.endsWith("/workers/domains")(path)) return "domains";
  return Str.endsWith("/entrypoint")(path) ? "rules" : undefined;
};

const reply = (request: HttpClientRequest, status: number, body: string) =>
  HttpClientResponse.fromWeb(
    request,
    new Response(body, {
      status,
      headers: { "content-type": "application/json" },
    })
  );

interface EnvelopeExtra {
  readonly result_info?: unknown;
}

const envelope = (result: unknown, extra: EnvelopeExtra = {}) =>
  JSON.stringify({
    success: true,
    errors: [],
    messages: [],
    result,
    ...extra,
  });

export const failure = ({
  code,
  message,
}: {
  readonly code: number;
  readonly message: string;
}) =>
  JSON.stringify({
    success: false,
    errors: [{ code, message }],
    messages: [],
    result: null,
  });

const answer = (world: World, path: string, method: string) => {
  if (method !== "GET")
    return envelope({ id: "written", tag: "script-id", zone_id: "zone-id" });
  switch (endpointOf(path)) {
    case "settings":
      return envelope({ tags: world.tags, bindings: [] });
    case "deployments":
      return envelope({
        deployments: [
          {
            id: "deployment-id",
            created_on: "2026-12-20T19:00:00Z",
            source: "api",
            strategy: "percentage",
            author_email: EMAIL,
            versions: world.versions,
          },
        ],
      });
    case "domains":
      return envelope(
        world.domains,
        world.resultInfo === undefined ? {} : { result_info: world.resultInfo }
      );
    case "rules":
      return world.rules === undefined
        ? undefined
        : envelope({
            id: "ruleset-id",
            kind: "zone",
            name: "default",
            phase: "http_request_dynamic_redirect",
            version: "1",
            last_updated: "2026-12-20T19:00:00Z",
            rules: world.rules,
          });
    case undefined:
      if (Str.endsWith("/workers/scripts")(path))
        return envelope([{ id: "proofseam-site", tag: "script-id" }]);
      if (Str.endsWith("/zones")(path))
        return envelope([
          { id: "zone-id", name: "proofseam.com", account: { id: ACCOUNT } },
        ]);
      return envelope({ enabled: false, previews_enabled: false });
  }
};

export const makeApi = ({
  world,
  faults = {},
}: {
  readonly world: World;
  readonly faults?: { readonly [K in Endpoint]?: Fault };
}) => {
  const requests: string[] = [];
  const client = HttpClient.make((request, url) =>
    Effect.suspend(() => {
      requests.push(`${request.method} ${url.pathname}`);
      const endpoint = endpointOf(url.pathname);
      const fault = endpoint === undefined ? undefined : faults[endpoint];
      if (fault?.kind === "network")
        return Effect.fail(
          new HttpClientError.HttpClientError({
            reason: new HttpClientError.TransportError({ request }),
          })
        );
      if (fault?.kind === "reply")
        return Effect.succeed(reply(request, fault.status, fault.body));
      const body = answer(world, url.pathname, request.method);
      return Effect.succeed(
        body === undefined
          ? reply(
              request,
              404,
              failure({
                code: 10003,
                message: "could not find entrypoint ruleset",
              })
            )
          : reply(request, 200, body)
      );
    })
  );
  return { client, requests };
};
