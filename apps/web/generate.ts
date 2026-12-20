import { execFileSync } from "node:child_process";
import { copyFileSync } from "node:fs";

import { NodeServices } from "@effect/platform-node";
import { writeFileAtomic } from "@milkenjoyer/lint/fs-atomic";
import { Effect } from "effect";
import * as Str from "effect/String";
import { HtmlServer } from "effect/ui/html";

import { LabView } from "./src/lab.ts";
import { SiteView } from "./src/site.ts";
const gitSha = Str.trim(
  execFileSync("git", ["rev-parse", "HEAD"], {
    encoding: "utf8",
  })
);
const { html } = await Effect.runPromise(
  HtmlServer.renderToHtml(SiteView.component, {})
);
const lab = await Effect.runPromise(
  HtmlServer.renderToHtml(LabView.component, {})
);
await Effect.runPromise(
  writeFileAtomic(
    "index.html",
    `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="x-build" content="${gitSha}"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Proofseam · Compare Lean specifications</title><meta name="description" content="Compare Lean theorems and see which guarantees changed, even when both proofs compile. Explore three examples and replay Proofseam CLI results."><link rel="canonical" href="https://www.proofseam.com/"><link rel="stylesheet" href="/src/site.css"></head><body>${Str.replace(html, '<div id="lab-root"></div>', '<div id="lab-root">' + lab.html + "</div>")}<script type="application/json" id="state">${HtmlServer.serializeState(lab.state)}</script><script type="module" src="/src/client.ts"></script></body></html>`
  ).pipe(Effect.provide(NodeServices.layer))
);
copyFileSync("../../skills/proofseam/SKILL.md", "public/llms.txt");
