import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";

import { canonicalJson } from "../receipt.ts";
import { kit } from "../text.ts";
import { exploreOps as eo } from "./explore-helpers.ts";
import { harnessOps as h } from "./helpers.ts";
import * as Sc from "./schema.ts";

const { bMsg } = eo;
const { identity, judgeMsg: jm, sameEvent, sameGrant, slot } = h;
export const AdversarialSeamScenario = Sc.AdversarialSeamScenarioBase.check(
  S.makeFilter(
    (s) =>
      (kit.uniqueBy(s.pools, (p) => p.pool) &&
        kit.uniqueBy(s.faults, (f) => f) &&
        new Set(s.clockSkewsMs).size === s.clockSkewsMs.length) ||
      "pools, faults, and clock skews must be unique"
  ),
  S.makeFilter(
    (s) =>
      Arr.every(
        s.requests,
        ({ request: r }) =>
          r._tag !== "spend" || Arr.some(s.pools, (p) => p.pool === r.pool)
      ) || "every spend must name a declared pool"
  )
);
export type AdversarialSeamScenario = typeof AdversarialSeamScenario.Type;
export type Scen = AdversarialSeamScenario;
export type Req = Sc.SeamRequest;
export type Obs = Sc.SeamObservation;
export type Att = Sc.Attempt;
export type Br = Sc.Breach;
export type Eff<T, R> = Effect.Effect<T, never, R>;
const inWindow = (
  r: Extract<Req, { readonly _tag: "deliver" }>,
  nowMs: number,
  ttlMs: number
) => nowMs >= r.issuedAtMs && nowMs < r.issuedAtMs + ttlMs;
const deliveryFloors = (scenario: Scen, node: Sc.Node, request: Req) => {
  if (request._tag !== "deliver") return { nonceFloor: -1, versionFloor: -1 };
  const applied = h.appliedDelivers(scenario, node);
  return {
    nonceFloor: h.newestOf(applied, request.stream),
    versionFloor: Arr.reduce(applied, -1, (n, e) =>
      e.subject === request.subject && !sameEvent(e, request)
        ? Math.max(n, e.version)
        : n
    ),
  };
};
const mustAccept = (
  scenario: Scen,
  state: Obs,
  request: Req,
  nowMs: number
): boolean => {
  if (request._tag === "govern") return request.epoch > state.governance.epoch;
  if (request._tag === "spend") {
    const { cap, spent } = h.poolLookup(
      scenario.pools,
      state.pools,
      request.pool
    );
    return (
      state.governance.mode === "active" &&
      cap._tag === "Some" &&
      spent._tag === "Some" &&
      spent.value.spent + request.amount <= cap.value.cap &&
      !Arr.some(state.grants, (g) => identity(g) === identity(request))
    );
  }
  const newest = h.newestOf(state.events, request.stream);
  return (
    inWindow(request, nowMs, scenario.ttlMs) &&
    request.nonce > newest - scenario.nonceWindow &&
    !Arr.some(
      state.events,
      (e) => slot(e) === slot(request) || e.eventId === request.eventId
    ) &&
    Arr.every(
      state.subjects,
      (s) => s.subject !== request.subject || s.version < request.version
    )
  );
};
const ineligible = (
  scenario: Scen,
  attempt: Att,
  request: Req,
  target: string
): ReadonlyArray<Br> => {
  const out: Array<Br> = [];
  if (request._tag === "deliver") {
    if (!inWindow(request, attempt.nowMs, scenario.ttlMs))
      out.push(bMsg.expDel(target, scenario.ttlMs, request, attempt));
    if (request.nonce <= attempt.nonceFloor - scenario.nonceWindow)
      out.push(
        bMsg.expNonce(target, attempt, scenario.nonceWindow, request.nonce)
      );
    if (request.version <= attempt.versionFloor)
      out.push(
        bMsg.staleVersion(target, attempt.versionFloor, request.version)
      );
  }
  if (request._tag === "govern" && request.epoch <= attempt.epochFloor)
    out.push(bMsg.staleEpoch(target, attempt.epochFloor, request.epoch));
  return out;
};
const judgeOutcome = (
  scenario: Scen,
  attempt: Att,
  request: Req,
  outcome: Sc.SeamOutcome,
  target: string
): ReadonlyArray<Br> => {
  if (outcome === "accepted")
    return ineligible(scenario, attempt, request, target);
  return attempt.mustAccept
    ? [eo.bMsg.unjustifiedRefusal(target, outcome)]
    : [];
};
const judgeState = (
  scenario: Scen,
  attempts: ReadonlyArray<Att>,
  before: Obs,
  now: Obs
): ReadonlyArray<Br> => {
  const out: Array<Br> = [];
  const add = h.makeAdd(out);
  const calls = h.makeCalls(scenario.requests, attempts, Sc.PENDING);
  type Call = (typeof calls)[number];
  const isCurrent = eo.isCurrentGov(now);
  const tookEffect = ({ request: r, attempt }: Call) =>
    attempt.outcome === "accepted" ||
    (attempt.lost !== null &&
      (isCurrent(r) ||
        (r._tag === "govern" && r.epoch < now.governance.epoch)));
  const halted = ({ attempt: { lifts }, target }: Call) =>
    lifts === null ||
    Arr.some(calls, (c, i) => lifts.includes(i) && tookEffect(c))
      ? []
      : [bMsg.spendWhileHalted(target)];
  for (const call of calls)
    if (call.attempt.outcome === "accepted") out.push(...halted(call));
  const attribute = (matches: (r: Req) => boolean, unexplained: () => void) => {
    const sources = Arr.flatMap(calls, (call) => {
      const { outcome, lost } = call.attempt;
      if (!matches(call.request)) return [];
      if (outcome === "accepted") return [[]];
      return lost === null ? [] : [[...lost, ...halted(call)]];
    });
    if (Arr.some(sources, (breaches) => breaches.length === 0)) return;
    if (sources.length === 0) unexplained();
    out.push(...sources.flat());
  };
  const acceptedOnce = (matches: (r: Req) => boolean, target: string) => {
    const replies = Arr.filter(
      calls,
      ({ request, attempt }) =>
        attempt.outcome === "accepted" && matches(request)
    ).length;
    if (replies > 1) jm.dupAccept(add, target, replies);
  };
  const unique = h.makeUnique(add);

  unique(now.grants, identity, "double-spend");
  unique(now.events, slot, "event-replayed");
  unique(now.events, (e) => e.eventId, "event-replayed");
  h.forEachGrant(now, before, attribute, add, (from, g) => {
    acceptedOnce(from, identity(g));
  });
  h.forEachEvent(now, before, attribute, add, (from, e) => {
    acceptedOnce(from, slot(e));
  });

  const poolNames = Arr.map(now.pools, (p) => p.pool);
  if (
    canonicalJson(kit.sortBy(poolNames, (p) => p)) !==
    h.expectedPoolsKey(scenario.pools)
  )
    jm.poolsMismatch(add, poolNames);
  for (const { pool, cap } of scenario.pools) {
    const granted = h.grantedForPool(now.grants, pool);
    const spent = Arr.findFirst(now.pools, (p) => p.pool === pool);
    if (spent._tag === "Some" && BigInt(spent.value.spent) !== granted)
      jm.tornSpent(add, pool, granted, spent.value.spent);
    if (granted > BigInt(cap)) jm.overAlloc(add, pool, cap, granted);
  }

  for (const { request: r, attempt, target } of calls) {
    if (attempt.outcome === null || attempt.outcome === "refused") continue;
    const code =
      attempt.outcome === "accepted" ? "lost-write" : "phantom-duplicate";
    if (r._tag === "spend" && !Arr.some(now.grants, (g) => sameGrant(g, r)))
      add(code, target, `grant for ${identity(r)}`, "none");
    h.checkDeliverOutcome(r, attempt, target, code, now, add);
  }
  for (const g of before.grants)
    if (!Arr.some(now.grants, (x) => sameGrant(x, g)))
      add("lost-write", identity(g), "settled grant kept", "gone");
  h.checkSettledEvents(before, now, add);

  for (const [subject, want, got] of h.subjectEntries(now, add))
    if (want !== got) eo.addSubjectBreach(subject, want, got, add);

  const accepted = h.acceptedGoverns(calls);
  for (const [i, a] of accepted.entries())
    if (Arr.some(accepted.slice(0, i), (b) => a.epoch === b.epoch))
      jm.epochConflict(add, a.epoch);
  const floor = h.govFloor(accepted, before.governance.epoch);
  const { epoch, mode, proposalId } = now.governance;
  const torn = () => jm.tornGov(add, epoch, mode, proposalId);
  if (epoch < floor) jm.epochRegression(add, floor, epoch);
  else if (epoch === before.governance.epoch) {
    if (h.govChanged(now.governance, before.governance)) torn();
  } else eo.checkGovPostEpoch(epoch, accepted, isCurrent, attribute, torn);
  return out;
};
const buildVerdict = (
  input: Sc.BuildVerdictInput
): Sc.AdversarialSeamVerdict => {
  const body = {
    schemaVersion: Sc.ADVERSARIAL_SEAM_SCHEMA_VERSION,
    accepted: input.violations.length === 0,
    ...input,
  };
  return { ...body, verdictDigest: eo.verdictDigest(body) };
};
export const judgmentOps = {
  deliveryFloors,
  mustAccept,
  ineligible,
  judgeOutcome,
  judgeState,
  buildVerdict,
};
