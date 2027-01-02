import * as fs from "node:fs";
import * as path from "node:path";

import { cli, readInstalledPin } from "../runtime-loading/fixtures.fake.ts";
import { spockVendorBinary } from "../runtime.ts";

const realSpockRoot = fs.realpathSync(
  path.join(cli, "node_modules", "spock-cli")
);
export const realSpockBin = spockVendorBinary({ root: realSpockRoot });
export const spockPin = readInstalledPin("spock-cli");

const makeFakeBin = (dir: string, name: string, script: string): string => {
  const file = path.join(dir, name);
  fs.mkdirSync(dir, { recursive: true });
  fs.writeFileSync(file, `#!/bin/sh\n${script}\n`, { mode: 0o755 });
  return file;
};

export const spockDriftFixturesOps = {
  makeFakeBin,
};

export const installFakeSpockPkg = (input: {
  readonly base: string;
  readonly version: string;
  readonly binary: string | undefined;
  readonly pkgName?: string;
}) => {
  const root = path.join(input.base, "node_modules", "spock-cli");
  fs.mkdirSync(root, { recursive: true });
  fs.writeFileSync(
    path.join(root, "package.json"),
    JSON.stringify({
      name: input.pkgName ?? "spock-cli",
      version: input.version,
    }),
    "utf8"
  );
  if (input.binary !== undefined) {
    const rel = path.relative(realSpockRoot, realSpockBin);
    const dest = path.join(root, rel);
    fs.mkdirSync(path.dirname(dest), { recursive: true });
    fs.symlinkSync(input.binary, dest);
  }
  return root;
};

export const installFakeFormalSharingSpock = (input: {
  readonly base: string;
  readonly spockVersion: string;
  readonly spockBinary: string | undefined;
}) => {
  const formalRoot = path.join(
    input.base,
    "node_modules",
    "@milkenjoyer",
    "formal"
  );
  fs.mkdirSync(path.join(formalRoot, "dist"), { recursive: true });
  fs.writeFileSync(
    path.join(formalRoot, "package.json"),
    JSON.stringify({
      name: "@milkenjoyer/formal",
      version: readInstalledPin("@milkenjoyer/formal"),
      type: "module",
      exports: {
        "./spock": "./dist/spock.mjs",
      },
    }),
    "utf8"
  );
  const entry = path.join(formalRoot, "dist", "spock.mjs");
  fs.writeFileSync(entry, "export const runSpockCheck = () => {};\n", "utf8");
  if (input.spockBinary !== undefined || input.spockVersion !== "absent") {
    installFakeSpockPkg({
      base: formalRoot,
      version: input.spockVersion,
      binary: input.spockBinary,
    });
  }
  return entry;
};
