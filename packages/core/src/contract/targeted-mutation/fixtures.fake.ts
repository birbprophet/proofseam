import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";

export const codesOf = (v: C.TargetedMutationVerdict) =>
  Arr.dedupe(Arr.map(v.violations, (f) => f.code));

export const TS_POOL = `
export const CAP = 100;
export function checkCap(amount: number, cap: number): boolean {
  const label = "10";
  const big = 100;
  const note = amount + 10;
  if (amount < cap) {
    return label.length > 0 && big >= note;
  }
  return false;
}
export const feeBps = (x: number): number => x * 10;
export class Vault {
  public allow(balance: number, limit: number): boolean {
    return balance <= limit;
  }
}
`;

export const RS_POOL = `
pub const CAP: u64 = 100;
pub fn check_cap(amount: u64, limit: u64) -> bool {
    let _msg = "10 < 20";
    let _raw = r#"10 <= 100"#;
    let _big = 100u64;
    let _base = 10u64;
    let _v: Vec<u64> = Vec::<u64>::new();
    if amount < limit && _v.is_empty() {
        return true;
    }
    false
}
pub struct Pool;
impl Pool {
    pub fn ready(open: bool) -> bool {
        if open {
            return true;
        }
        false
    }
}
`;
