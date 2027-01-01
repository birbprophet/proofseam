import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Predicate from "effect/Predicate";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";

type TaskField = string | boolean;
type Task = Readonly<Record<string, TaskField>>;
type NodeVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | RegExp
  | ReadonlyArray<NodeVal>
  | { readonly [key: string]: NodeVal };
type Node = Readonly<Record<string, NodeVal>>;

const isNode = (v: unknown): v is Node => Predicate.isObject(v);
const nodesAt = (node: Node, key: string): ReadonlyArray<Node> => {
  const value = node[key];
  return Arr.isArray(value) ? Arr.filter(value, isNode) : [];
};
const childAt = (node: Node, key: string): Node | undefined => {
  const value = node[key];
  return isNode(value) ? value : undefined;
};

const memberName = (member: Node): string | undefined => {
  const key = childAt(member, "key");
  if (member["type"] !== "ObjectProperty" || member["computed"] === true)
    return undefined;
  const name = key?.["type"] === "Identifier" ? key["name"] : key?.["value"];
  return typeof name === "string" ? name : undefined;
};

const membersOf = (
  node: Node | undefined
): ReadonlyMap<string, Node> | undefined => {
  if (node?.["type"] !== "ObjectExpression") return undefined;
  const members = new Map<string, Node>();
  for (const member of nodesAt(node, "properties")) {
    const name = memberName(member);
    const value = childAt(member, "value");
    if (name === undefined || value === undefined || members.has(name))
      return undefined;
    members.set(name, value);
  }
  return members;
};

const taskOf = (node: Node): Task | undefined => {
  const fields = membersOf(node);
  if (fields === undefined) return undefined;
  const task: Array<readonly [string, TaskField]> = [];
  for (const [name, { type, value }] of fields) {
    if (
      (type !== "StringLiteral" && type !== "BooleanLiteral") ||
      (typeof value !== "string" && typeof value !== "boolean")
    )
      return undefined;
    task.push([name, value]);
  }
  return Rec.fromEntries(task);
};

const configOf = (body: ReadonlyArray<Node>): Node | undefined => {
  const [exported] = Arr.filter(
    body,
    (node) => node["type"] === "ExportDefaultDeclaration"
  );
  const call =
    exported === undefined ? undefined : childAt(exported, "declaration");
  if (call?.["type"] !== "CallExpression") return undefined;
  return childAt(call, "callee")?.["name"] === "defineConfig"
    ? nodesAt(call, "arguments")[0]
    : undefined;
};

export const parseViteTasks = (
  source: string
): Result.Result<Readonly<Record<string, Task>>, string> => {
  const parsed = Result.try({
    try: (): unknown =>
      parse(source, { sourceType: "module", plugins: ["typescript"] }).program,
    catch: () => "cannot parse vite.config.ts",
  });
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
  const program = isNode(parsed.success) ? parsed.success : {};
  const run = membersOf(configOf(nodesAt(program, "body")))?.get("run");
  const nodes = membersOf(membersOf(run)?.get("tasks"));
  const refused = Result.fail(
    "vite.config.ts does not define its tasks as one literal object"
  );
  if (nodes === undefined) return refused;
  const tasks: Array<readonly [string, Task]> = [];
  for (const [name, node] of nodes) {
    const task = taskOf(node);
    if (task === undefined) return refused;
    tasks.push([name, task]);
  }
  return Result.succeed(Rec.fromEntries(tasks));
};
