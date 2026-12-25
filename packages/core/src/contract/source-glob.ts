import * as Arr from "effect/Array";
import * as S from "effect/Schema";
import * as Str from "effect/String";

export const isConfinedPath = (p: string): boolean =>
  !Str.startsWith("/")(p) &&
  !Str.includes("\\")(p) &&
  !Str.includes("\0")(p) &&
  !/^[A-Za-z]:/u.test(p) &&
  !Arr.contains(Str.split("/")(p), "..");

export const toSourcePath = (input: {
  readonly path: string;
  readonly separator: string;
}): string =>
  input.separator === "\\" ? Str.replaceAll("\\", "/")(input.path) : input.path;

const UNSUPPORTED = /[[\]{}|]|^!|[?*+@!]\(/u;

const globProblem = (glob: string): string | undefined => {
  if (!isConfinedPath(glob)) return "glob escapes the scanned directory";
  if (UNSUPPORTED.test(glob))
    return "glob supports only *, ?, and ** (no brackets, braces, or negation)";
  const segments = Str.split("/")(glob);
  if (Arr.some(segments, (s) => s === "" || s === "."))
    return "glob has an empty or . path segment";
  if (Arr.some(segments, (s: string) => s !== "**" && Str.includes("**")(s)))
    return "** must be a whole path segment";
  return undefined;
};

const SourceGlob = S.String.check(
  S.makeFilter((glob: string) => globProblem(glob) ?? true)
);
export const SourceGlobs = S.NonEmptyArray(SourceGlob);

const matchSequence = (input: {
  readonly pattern: ReadonlyArray<string>;
  readonly items: ReadonlyArray<string>;
  readonly many: string;
  readonly one: (pattern: string, item: string) => boolean;
}): boolean => {
  const { pattern, items, many, one } = input;
  let [p, i, star, mark] = [0, 0, -1, 0];
  while (i < items.length) {
    const token = pattern[p];
    if (token === many) {
      star = p;
      mark = i;
      p += 1;
    } else if (token !== undefined && one(token, items[i] ?? "")) {
      p += 1;
      i += 1;
    } else if (star >= 0) {
      mark += 1;
      p = star + 1;
      i = mark;
    } else return false;
  }
  return Arr.every(pattern.slice(p), (token) => token === many);
};

const matchSegment = (pattern: string, segment: string): boolean =>
  matchSequence({
    pattern: Array.from(pattern),
    items: Array.from(segment),
    many: "*",
    one: (token, char) => token === "?" || token === char,
  });

export const matchesSourceGlob = (input: {
  readonly glob: string;
  readonly file: string;
}): boolean =>
  matchSequence({
    pattern: Str.split("/")(input.glob),
    items: Str.split("/")(input.file),
    many: "**",
    one: matchSegment,
  });

export interface SourceScope {
  readonly include?: ReadonlyArray<string> | undefined;
  readonly exclude?: ReadonlyArray<string> | undefined;
}

export const sourceGlobReaches = (input: {
  readonly glob: string;
  readonly directory: string;
}): boolean => {
  const pattern = Str.split("/")(input.glob);
  let reachable = new Set([0]);
  for (const segment of Str.split("/")(input.directory)) {
    const next = new Set<number>();
    for (const i of reachable) {
      const token = pattern[i];
      if (token === "**") next.add(i);
      else if (token !== undefined && matchSegment(token, segment))
        next.add(i + 1);
    }
    reachable = next;
  }
  return Arr.some([...reachable], (i) => i < pattern.length);
};

export const isInSourceScope = (input: {
  readonly scope: SourceScope;
  readonly file: string;
}): boolean => {
  const { scope, file } = input;
  const hit = (glob: string) => matchesSourceGlob({ glob, file });
  return (
    (scope.include === undefined || Arr.some(scope.include, hit)) &&
    !Arr.some(scope.exclude ?? [], hit)
  );
};

export const describeSourceScan = (input: {
  readonly scope?: SourceScope | undefined;
  readonly scannedFiles: number;
}): ReadonlyArray<string> => {
  const shown = formatSourceScope(input.scope ?? {});
  return shown === ""
    ? []
    : [`Scanned ${String(input.scannedFiles)} file(s) in scope: ${shown}`];
};

export const sourceScopeRefusal = (input: {
  readonly scope: SourceScope;
  readonly files: ReadonlyArray<string>;
}): string | undefined => {
  const { scope, files } = input;
  if (scope.include === undefined && scope.exclude === undefined)
    return undefined;
  const idle = Arr.filter(
    scope.include ?? [],
    (glob) => !Arr.some(files, (file) => matchesSourceGlob({ glob, file }))
  );
  if (idle.length > 0)
    return `Include glob matches no source file: ${Arr.join(idle, ", ")}`;
  return Arr.some(files, (file) => isInSourceScope({ scope, file }))
    ? undefined
    : "Include and exclude globs leave no source file to scan";
};

export const formatSourceScope = (scope: SourceScope): string =>
  Arr.join(
    [
      ...(scope.include === undefined
        ? []
        : [`include ${Arr.join(scope.include, ", ")}`]),
      ...(scope.exclude === undefined
        ? []
        : [`exclude ${Arr.join(scope.exclude, ", ")}`]),
    ],
    "; "
  );
