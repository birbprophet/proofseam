import { putFile } from "./consumer-harness.fake.ts";

const LIVE = `def verdict (flag : Bool) : String :=
  if flag then "yes" else "no"

theorem verdict_spec (flag : Bool) :
    verdict flag = if flag then "yes" else "no" := rfl

private def row (n : Nat) : String := verdict (n % 2 == 0)

def vectors (seed : Nat) : List String :=
  [row seed, row (seed + 1)]
`;
export const BINDING = {
  moduleName: "Live",
  target: "verdict",
  theorem: "verdict_spec",
  entry: "vectors",
  seed: 2,
  artifactPath: "golden.txt",
};
export const plantLive = (dir: string) => {
  const put = putFile(dir);
  put("lean/Live.lean", LIVE);
  put("lean/lakefile.toml", 'name = "demo"\n\n[[lean_lib]]\nname = "Live"\n');
  put("golden.txt", "yes\nno\n");
  put("drifted.txt", "yes\nyes\n");
  return put;
};
