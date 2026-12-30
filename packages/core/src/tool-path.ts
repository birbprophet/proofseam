import * as P from "node:path";

import * as A from "effect/Array";
import * as Str from "effect/String";

const usable = (root: string | undefined): root is string =>
  root !== undefined &&
  P.isAbsolute(root) &&
  !/[\0\r\n]/u.test(root) &&
  !Str.includes(P.delimiter)(root);

export const toolDirs = (env: NodeJS.ProcessEnv) => {
  const existing = Str.split(P.delimiter)(env["PATH"] ?? "");
  const roots = A.filter([env["CARGO_HOME"], env["ELAN_HOME"]], usable);
  const home = env["HOME"];
  if (usable(home)) roots.push(P.join(home, ".cargo"), P.join(home, ".elan"));
  const fallback = A.map(roots, (root) => P.join(root, "bin"));
  return A.dedupe([...existing, ...fallback]);
};

export const hostSearchPath = (path: string | undefined) =>
  A.join(toolDirs({ ...process.env, PATH: path }), P.delimiter);
