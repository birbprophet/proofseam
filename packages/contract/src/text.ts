import * as S from "effect/Schema";

declare global {
  interface String {
    isWellFormed(): boolean;
  }
}

export const isWellFormed = (s: string): boolean => s.isWellFormed();
const wellFormed = S.makeFilter((s: string) => isWellFormed(s) || "bad UTF-16");
export const WellFormedText = S.String.check(wellFormed);
export const WellFormedString = S.NonEmptyString.check(wellFormed);
