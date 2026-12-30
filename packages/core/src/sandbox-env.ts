import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";

export const MIN_ENV = { PATH: "/usr/bin:/bin" };

export const sandboxEnvironment = ({
  env,
  validate,
}: {
  readonly env: Readonly<Record<string, string>>;
  readonly validate: (key: string, value: string) => void;
}) => {
  const args = ["--clearenv"];
  const entries = Arr.sortWith(
    Rec.toEntries(env),
    ([key]) => key,
    Order.String
  );
  for (const [key, value] of entries) {
    validate(key, value);
    args.push("--setenv", key, value);
  }
  return args;
};
