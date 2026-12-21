import { readFileSync } from "node:fs";

import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

const css = readFileSync(new URL("./theme.css", import.meta.url), "utf8");
const tokens = new Map(
  Array.from(
    Str.matchAll(/--([a-z][\w-]*):\s*([^;]+);/g)(css),
    ([, name, value]) =>
      [name, Str.trim(Str.replace(/\s+/g, " ")(value))] as const
  )
);

export const token = (name: string): string => {
  const value = tokens.get(name);
  if (value === undefined) throw new Error(`Unknown theme token --${name}`);
  return value;
};

export const pixels = (name: string): readonly number[] =>
  Array.from(Str.matchAll(/(\d+(?:\.\d+)?)px/g)(token(name)), ([, n]) =>
    Number(n)
  );

export const curve = (name: string): readonly number[] =>
  Array.from(Str.matchAll(/\d+(?:\.\d+)?/g)(token(name)), ([n]) => Number(n));

export const inlineTokens = (source: string): string => {
  const used = new Set<string>();
  const visit = (value: string) => {
    for (const [, name] of Str.matchAll(/var\(--([\w-]+)\)/g)(value)) {
      if (used.has(name)) continue;
      used.add(name);
      visit(token(name));
    }
  };
  visit(source);
  const root = Arr.join(
    Array.from(used, (name) => `--${name}:${token(name)}`),
    ";"
  );
  return `:root{${root}}${source}`;
};

type Rgb = readonly [number, number, number];
const WHITE: Rgb = [255, 255, 255];
const channel = (hex: string, at: number) =>
  Number.parseInt(Str.slice(at, at + 2)(hex), 16);

const paint = (name: string, under: Rgb): Rgb => {
  const hex = token(`color-${name}`);
  const alpha = hex.length === 9 ? channel(hex, 7) / 255 : 1;
  const mix = (i: 0 | 1 | 2) =>
    channel(hex, 1 + i * 2) * alpha + under[i] * (1 - alpha);
  return [mix(0), mix(1), mix(2)];
};

const luminance = (color: Rgb): number => {
  const [r, g, b] = Arr.map(color, (value) => {
    const c = value / 255;
    return c <= 0.04045 ? c / 12.92 : ((c + 0.055) / 1.055) ** 2.4;
  });
  return 0.2126 * r + 0.7152 * g + 0.0722 * b;
};

export interface Pair {
  readonly fg: string;
  readonly bg: string;
  readonly min: number;
  readonly ratio: number;
}

const measure = (
  fg: string,
  bg: string,
  min: number,
  under: Rgb = WHITE
): Pair => {
  const back = paint(bg, under);
  const a = luminance(paint(fg, back)) + 0.05;
  const b = luminance(back) + 0.05;
  return { fg, bg, min, ratio: Math.max(a, b) / Math.min(a, b) };
};

export const TEXT_ROLES = [
  "ink",
  "ink-muted",
  "original",
  "revised",
  "pass",
] as const;
export const SURFACES = [
  "surface-sunken",
  "surface",
  "surface-raised",
  "surface-active",
  "surface-scrim",
] as const;

export const contrast: readonly Pair[] = [
  ...Arr.flatMap(TEXT_ROLES, (fg) =>
    Arr.map(SURFACES, (bg) => measure(fg, bg, 4.5))
  ),
  ...Arr.map(
    ["surface-inverse", "original", "revised", "pass"] as const,
    (bg) => measure("ink-inverse", bg, 4.5)
  ),
  measure("ink", "selection", 4.5),
  ...Arr.flatMap(["surface-sunken", "surface"] as const, (under) => [
    measure("original", "original-wash", 4.5, paint(under, WHITE)),
    measure("revised", "revised-wash", 4.5, paint(under, WHITE)),
  ]),
  ...Arr.flatMap(["line-control", "focus"] as const, (fg) =>
    Arr.map(["surface-sunken", "surface", "surface-raised"] as const, (bg) =>
      measure(fg, bg, 3)
    )
  ),
];

export const ratio = ({ fg, bg }: Pick<Pair, "fg" | "bg">): string => {
  const pair = Arr.findFirst(
    contrast,
    (item) => item.fg === fg && item.bg === bg
  );
  if (Option.isNone(pair)) throw new Error(`Unmeasured pair ${fg} on ${bg}`);
  return (Math.floor(pair.value.ratio * 100) / 100).toFixed(2);
};

export const assertContrast = () => {
  for (const { fg, bg, min, ratio: value } of contrast) {
    if (value < min)
      throw new Error(`${fg} on ${bg} is ${value.toFixed(2)}:1, needs ${min}`);
  }
};
