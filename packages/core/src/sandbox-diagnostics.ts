import * as Result from "effect/Result";
import * as Str from "effect/String";

import { readUtf8Strict } from "./strict-utf8.ts";

export const BWRAP_APPARMOR_PROFILE = `abi <abi/4.0>,
include <tunables/global>

profile bwrap /usr/bin/bwrap flags=(unconfined) {
  userns,
  include if exists <local/bwrap>
}`;

export type BwrapPreflightFailureKind =
  | "missing"
  | "userns-apparmor"
  | "userns-blocked"
  | "timeout"
  | "other";

const isAppArmorUsernsRestricted = (): boolean => {
  if (process.platform !== "linux") return false;
  const raw = Result.try(() =>
    readUtf8Strict("/proc/sys/kernel/apparmor_restrict_unprivileged_userns")
  );
  return Result.isSuccess(raw) && Str.trim(raw.success) === "1";
};

const USERNS_BLOCKED_RE =
  /(?:creating new namespace failed|setting up uid map|no permissions to creat(?:e|ing) new namespace|unprivileged user namespace|operation not permitted|permission denied)/iu;
const APPARMOR_HINT_RE = /(?:apparmor|unprivileged[_ ]userns|aa-status)/iu;
const TIMEOUT_RE = /(?:timeout|timed out)/iu;

export const classifyBwrapPreflightFailure = (i: {
  readonly detail: string;
  readonly appArmorRestricted: boolean;
}): BwrapPreflightFailureKind => {
  if (TIMEOUT_RE.test(i.detail)) return "timeout";
  if (APPARMOR_HINT_RE.test(i.detail)) return "userns-apparmor";
  if (USERNS_BLOCKED_RE.test(i.detail))
    return i.appArmorRestricted ? "userns-apparmor" : "userns-blocked";
  return "other";
};

export const formatSandboxPreflightFailure = (i: {
  readonly kind: BwrapPreflightFailureKind;
  readonly command: string;
  readonly detail?: string | undefined;
}): string => {
  const det = i.detail === undefined || i.detail === "" ? "" : `: ${i.detail}`;
  if (i.kind === "missing")
    return `OS sandbox binary unavailable (${process.platform === "darwin" ? "sandbox-exec" : "bwrap"} missing): ${i.command}`;
  if (i.kind === "userns-apparmor")
    return `OS sandbox preflight failed: possible AppArmor restriction on unprivileged user namespaces for ${i.command} on Linux${det}${i.command === "/usr/bin/bwrap" ? `\nAfter confirming the denial, an administrator can install this unconfined user namespace exception at /etc/apparmor.d/bwrap and reload AppArmor (sudo apparmor_parser -r /etc/apparmor.d/bwrap):\n${BWRAP_APPARMOR_PROFILE}` : ""}`;
  if (i.kind === "userns-blocked")
    return `OS sandbox preflight failed: ${i.command} is present, but user namespaces are possibly blocked${det}`;
  if (i.kind === "timeout")
    return `OS sandbox preflight timed out: ${i.command}${det}`;
  return `OS sandbox preflight failed (strict): ${i.detail ?? i.command}`;
};

export type ProbeFailure =
  | string
  | { readonly command: string; readonly detail?: string };

export const explainProbe = (failure: ProbeFailure): string => {
  if (typeof failure === "string") return failure;
  const { command, detail } = failure;
  if (detail === undefined)
    return formatSandboxPreflightFailure({ kind: "missing", command });
  const other = TIMEOUT_RE.test(detail) ? "timeout" : "other";
  const kind =
    process.platform === "linux"
      ? classifyBwrapPreflightFailure({
          detail,
          appArmorRestricted: isAppArmorUsernsRestricted(),
        })
      : other;
  return formatSandboxPreflightFailure({ command, detail, kind });
};
