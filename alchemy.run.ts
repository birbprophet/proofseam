import * as Cloudflare from "@alchemy.run/cloudflare";
import * as Alchemy from "alchemy";
import { localState } from "alchemy/State/LocalState";
import { passphraseEncryption } from "alchemy/State/PassphraseEncryption";
import { Config, Effect, Layer, Option } from "effect";

const state = Layer.unwrap(
  Effect.gen(function* () {
    const isCI = yield* Config.Boolean("CI").pipe(Config.withDefault(false));
    const stage = yield* Config.String("ALCHEMY_STAGE").pipe(
      Config.withDefault("")
    );
    const accountId = yield* Config.String("CLOUDFLARE_ACCOUNT_ID").pipe(
      Config.option,
      Effect.map(Option.getOrUndefined)
    );
    const useRemoteState = isCI || stage === "production";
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
  "proofseam-site",
  {
    providers: Cloudflare.providers(),
    state,
  },
  Effect.gen(function* () {
    const site = yield* Cloudflare.Website.StaticSite("Website", {
      name: "proofseam-site",
      domain: { name: "www.proofseam.com", redirects: ["proofseam.com"] },
      workersDev: false,
      command: "vp run web:build",
      outdir: "apps/web/dist",
      main: "./apps/web/worker/index.ts",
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
