import * as Cloudflare from "@alchemy.run/cloudflare";
import * as Alchemy from "alchemy";
import { localState } from "alchemy/State/LocalState";
import { passphraseEncryption } from "alchemy/State/PassphraseEncryption";
import { Config, Effect, Layer, Option } from "effect";

import { site as declared } from "./apps/web/src/deploy-site.ts";

const state = Layer.unwrap(
  Effect.gen(function* () {
    const isCI = yield* Config.Boolean("CI").pipe(Config.withDefault(false));
    const stage = yield* Alchemy.Stage;
    const accountId = yield* Config.String("CLOUDFLARE_ACCOUNT_ID").pipe(
      Config.option,
      Effect.map(Option.getOrUndefined)
    );
    const useRemoteState = isCI || stage === "prod";
    return (
      useRemoteState
        ? Cloudflare.state(
            accountId !== undefined && accountId.length > 0 ? { accountId } : {}
          )
        : localState()
    ).pipe(Layer.provide(passphraseEncryption()), Layer.orDie);
  }).pipe(Effect.orDie)
);

export default Alchemy.Stack(
  declared.stack,
  {
    providers: Cloudflare.providers(),
    state,
  },
  Effect.gen(function* () {
    const site = yield* Cloudflare.Website.StaticSite(declared.id, {
      name: declared.workerName,
      domain: declared.domain,
      workersDev: false,
      command: "vp run web:build",
      outdir: "apps/web/dist",
      main: "./apps/web/src/worker.ts",
      assets: {
        runWorkerFirst: [
          "/",
          "/index.html",
          "/robots.txt",
          "/llms.txt",
          "/llms-full.txt",
          "/openapi.json",
          "/auth.md",
          "/sitemap.xml",
          "/docs",
          "/docs/*",
          "/about",
          "/about/*",
          "/pricing",
          "/pricing/*",
          "/privacy",
          "/privacy/*",
          "/contact",
          "/contact/*",
          "/.well-known/*",
          "/api/*",
          "/mcp",
        ],
      },
      compatibility: { date: "2026-10-26" },
    });
    return { url: site.url };
  })
);
