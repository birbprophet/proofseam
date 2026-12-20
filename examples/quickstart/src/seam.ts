import { fee } from "./pricing.ts";

export const totalWithFee = (amount: bigint): bigint => amount + fee(amount);
