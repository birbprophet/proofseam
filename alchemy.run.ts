import * as Cloudflare from "@alchemy.run/cloudflare";
import * as Alchemy from "alchemy";
import { localState } from "alchemy/State/LocalState";
import { passphraseEncryption } from "alchemy/State/PassphraseEncryption";
import { Effect, Layer } from "effect";
export default Alchemy.Stack(
  "proofseam-site",
  {
    providers: Cloudflare.providers(),
    state: localState().pipe(
      Layer.provide(passphraseEncryption()),
      Layer.orDie
    ),
  },
  Effect.gen(function* () {
    const site = yield* Cloudflare.Website.StaticSite("Website", {
      name: "proofseam-site",
      domain: { name: "www.proofseam.com", redirects: ["proofseam.com"] },
      workersDev: false,
      command: "vp run web:build",
      outdir: "apps/web/dist",
      compatibility: { date: "2026-10-26" },
    });
    return { url: site.url };
  })
);
