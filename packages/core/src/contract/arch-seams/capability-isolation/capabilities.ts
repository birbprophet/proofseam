import * as Str from "effect/String";

import type { ForbiddenCapability } from "../schema.ts";

export const CAPABILITY_GLOBAL_MAP: Readonly<
  Record<ForbiddenCapability, ReadonlyArray<string>>
> = {
  dom: [
    "window",
    "document",
    "navigator",
    "location",
    "history",
    "localStorage",
    "sessionStorage",
    "HTMLElement",
    "Element",
    "Node",
    "DOMParser",
    "CustomEvent",
    "MutationObserver",
    "ResizeObserver",
    "IntersectionObserver",
    "requestAnimationFrame",
    "cancelAnimationFrame",
  ],
  webgl: [
    "WebGLRenderingContext",
    "WebGL2RenderingContext",
    "OffscreenCanvas",
    "HTMLCanvasElement",
    "ImageBitmap",
    "GPU",
    "GPUDevice",
    "AudioContext",
  ],
  network: [
    "fetch",
    "XMLHttpRequest",
    "WebSocket",
    "EventSource",
    "Request",
    "Response",
    "Headers",
    "BroadcastChannel",
  ],
  filesystem: ["FileSystemFileHandle", "FileSystemDirectoryHandle"],
  child_process: [],
  process: ["process"],
  random: [],
  timer: ["setTimeout", "setInterval", "setImmediate"],
};

export const CAPABILITY_MEMBER_MAP: Readonly<
  Record<ForbiddenCapability, ReadonlyArray<readonly [string, string]>>
> = {
  dom: [],
  webgl: [],
  network: [],
  filesystem: [
    ["Bun", "file"],
    ["Bun", "write"],
    ["Deno", "readFile"],
    ["Deno", "readTextFile"],
    ["Deno", "writeFile"],
    ["Deno", "writeTextFile"],
    ["Deno", "open"],
  ],
  child_process: [
    ["Bun", "spawn"],
    ["Bun", "spawnSync"],
    ["Deno", "Command"],
  ],
  process: [
    ["process", "env"],
    ["process", "exit"],
    ["process", "cwd"],
    ["process", "stdin"],
    ["process", "stdout"],
    ["process", "stderr"],
  ],
  random: [
    ["Math", "random"],
    ["crypto", "getRandomValues"],
    ["crypto", "randomUUID"],
    ["crypto", "randomBytes"],
  ],
  timer: [
    ["Date", "now"],
    ["performance", "now"],
  ],
};

export const CAPABILITY_IMPORT_MAP: Readonly<
  Record<ForbiddenCapability, ReadonlyArray<string>>
> = {
  dom: ["jsdom", "happy-dom", "linkedom"],
  webgl: ["gl", "three", "pixi.js", "@webgpu/types", "webgl"],
  network: [
    "node:http",
    "node:https",
    "node:http2",
    "node:net",
    "node:tls",
    "node:dgram",
    "node:dns",
    "node:dns/promises",
    "http",
    "https",
    "http2",
    "net",
    "tls",
    "dgram",
    "dns",
    "undici",
    "ws",
    "axios",
    "got",
  ],
  filesystem: [
    "node:fs",
    "node:fs/promises",
    "fs",
    "fs/promises",
    "node:sqlite",
  ],
  child_process: [
    "node:child_process",
    "child_process",
    "node:worker_threads",
    "worker_threads",
  ],
  process: ["node:process", "process"],
  random: ["node:crypto", "crypto"],
  timer: ["node:timers", "node:timers/promises", "timers", "timers/promises"],
};

export const GLOBAL_ROOTS = new Set(["globalThis", "global", "self"]);
export const WEBGL_CONTEXTS = new Set([
  "webgl",
  "webgl2",
  "experimental-webgl",
  "webgpu",
]);

const matchForbiddenImport = (
  specifier: string,
  forbidSet: ReadonlySet<ForbiddenCapability>
): ForbiddenCapability | undefined => {
  for (const cap of forbidSet) {
    const blocked = CAPABILITY_IMPORT_MAP[cap];
    for (const prefix of blocked) {
      if (specifier === prefix || Str.startsWith(`${prefix}/`)(specifier)) {
        return cap;
      }
    }
  }
  return undefined;
};

export const capabilityOps = {
  matchForbiddenImport,
} as const;
