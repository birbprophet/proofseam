import { fromApiToken } from "@distilled.cloud/cloudflare/Credentials";
import { NodeRuntime } from "@effect/platform-node";
import * as Config from "effect/Config";
import * as Console from "effect/Console";
import * as Effect from "effect/Effect";
import * as FetchHttpClient from "effect/http/FetchHttpClient";

import { preflight } from "./deploy-checks.ts";
import { site } from "./deploy-site.ts";

const program = Effect.gen(function* () {
  const accountId = yield* Config.NonEmptyString("CLOUDFLARE_ACCOUNT_ID");
  const apiToken = yield* Config.Redacted("CLOUDFLARE_API_TOKEN");
  const stage = yield* Config.NonEmptyString("ALCHEMY_STAGE");
  const { refusals, record } = yield* preflight({
    ...site,
    accountId,
    stage,
  }).pipe(Effect.provide(fromApiToken({ apiToken })));
  yield* Effect.forEach(record, (line) => Console.log(line), {
    concurrency: 1,
    discard: true,
  });
  yield* Effect.forEach(
    refusals,
    ({ code, detail }) => Console.error(`::error::refused ${code}: ${detail}`),
    { concurrency: 1, discard: true }
  );
  if (refusals.length > 0) return yield* Effect.fail("refused" as const);
  yield* Console.log("preflight passed");
}).pipe(
  Effect.timeout("3 minutes"),
  Effect.provide(FetchHttpClient.layer),
  Effect.catch((error) =>
    Console.error(
      error === "refused"
        ? "preflight refused the deploy"
        : `::error::preflight did not complete: ${error._tag}`
    ).pipe(Effect.andThen(Effect.sync(() => process.exit(1))))
  )
);

NodeRuntime.runMain(program, { disableErrorReporting: true });
