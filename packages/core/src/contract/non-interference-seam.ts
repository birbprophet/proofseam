import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { niCompareOps } from "./non-interference-compare.ts";
import {
  EQUITY_NON_INTERFERENCE_LAW,
  niSchemaOps,
  NON_INTERFERENCE_SCHEMA_VERSION,
  type NonInterferenceRun,
  NonInterferenceSeamInput,
  type NonInterferenceVerdict,
  type NonInterferenceViolationCode,
  type NonInterferenceWitness,
  type ParsedPolicy,
  type VerifyEquityNonInterferenceInput,
} from "./non-interference-schema.ts";
import {
  type CanonicalCheckArgs,
  niShapeOps,
} from "./non-interference-shape.ts";
import {
  classifyIeee754Bits,
  cloneSeamValue,
  compareSeamValues,
  decodeIeee754Bits,
  digestSeamValue,
  encodeSeamValue,
  EXACT_SEAM_FLOAT_POLICY,
  isNonBlankWellFormed,
  ownKeysSorted,
} from "./seam-value.ts";
import { parseStrictJson } from "./strict-json.ts";
import { strict } from "./text.ts";

export {
  CORE_PUBLIC_CHANNELS,
  decodeNonInterferenceSeamInput,
  EQUITY_NON_INTERFERENCE_LAW,
  NON_INTERFERENCE_SCHEMA_VERSION,
  NonInterferencePolicy,
  NonInterferenceRun,
  NonInterferenceSeamInput,
  NonInterferenceVerdict,
  NonInterferenceViolationCode,
  NonInterferenceWitness,
  PublicAmounts,
  PublicEmittedEvent,
  PublicExecutionOutput,
  type VerifyEquityNonInterferenceInput,
} from "./non-interference-schema.ts";

const sc = niSchemaOps;
const sh = niShapeOps;
const cm = niCompareOps;
const {
  CORE_CHANNEL_SET,
  formatChildPath,
  buildVerdict,
  refuseInput,
  canonicalDecimal,
  isNanValue,
} = sc;

const isExactJsonNumber = (lexeme: string): boolean => {
  const value = Number(lexeme);
  if (Number.isInteger(value) && !Number.isSafeInteger(value)) return false;
  return canonicalDecimal(lexeme) === canonicalDecimal(String(value));
};

const findInexactJsonNumber = (raw: string): string | undefined => {
  for (const [token] of Str.matchAll(sc.JSON_STRING_OR_NUMBER_RE)(raw)) {
    if (!Str.startsWith('"')(token) && !isExactJsonNumber(token)) return token;
  }
  return undefined;
};

const checkPublicValueCanonical = (args: CanonicalCheckArgs): void => {
  if (cm.checkCanonicalOther(args, checkPublicValueCanonical)) return;
  const { value, path } = args;
  if (typeof value === "number") {
    if (Number.isNaN(value))
      sh.pushCanonicalWitness(
        args,
        "nan-public-value",
        '["n","NaN"]',
        `NaN encountered in public output at ${path}`
      );
    else if (!Number.isFinite(value))
      sh.pushCanonicalWitness(
        args,
        "non-canonical-public-value",
        encodeSeamValue(value),
        `Non-finite number encountered in public output at ${path}`
      );
    else if (Object.is(value, -0))
      sh.pushCanonicalWitness(
        args,
        "non-canonical-public-value",
        '["n","-0"]',
        `Non-canonical negative zero (-0) encountered in public output at ${path}`
      );
    return;
  }
  const dec = decodeIeee754Bits(value);
  if (Result.isFailure(dec)) {
    sh.pushCanonicalWitness(
      args,
      "non-canonical-public-value",
      encodeSeamValue(value),
      `Malformed IEEE-754 bit encoding at ${path}: ${dec.failure}`
    );
    return;
  }
  if (dec.success.display !== undefined) {
    sh.pushCanonicalWitness(
      args,
      "non-canonical-public-value",
      encodeSeamValue(dec.success.display),
      `Auxiliary display field is forbidden on public IEEE-754 bit value at ${path}`,
      `${path}.display`
    );
    return;
  }
  const cls = classifyIeee754Bits(dec.success);
  if (cls === "nan")
    sh.pushCanonicalWitness(
      args,
      "nan-public-value",
      encodeSeamValue(dec.success),
      `IEEE-754 NaN (${dec.success.bits}) encountered in public output at ${path}`
    );
  else if (cls === "pos-inf" || cls === "neg-inf" || cls === "neg-zero")
    sh.pushCanonicalWitness(
      args,
      "non-canonical-public-value",
      encodeSeamValue(dec.success),
      `Non-canonical IEEE-754 ${cls} (${dec.success.bits}) encountered in public output at ${path}`
    );
};

const validateSingleRun = (
  run: NonInterferenceRun,
  baselineRunId: string,
  policy: ParsedPolicy,
  push: (w: NonInterferenceWitness) => void
): void => {
  sh.validateRunCore({
    run,
    baselineRunId,
    policy,
    push,
    checkCanonical: checkPublicValueCanonical,
  });
  const pub = run.publicOutput;
  if (pub.channels !== undefined) {
    for (const ch of ownKeysSorted(pub.channels)) {
      const chPath = formatChildPath("channels", ch);
      if (CORE_CHANNEL_SET.has(ch) || !policy.declaredChannels.has(ch))
        push({
          code: "undeclared-channel",
          channel: ch,
          baselineRunId,
          perturbedRunId: run.runId,
          fieldPath: chPath,
          baselineValue: "",
          perturbedValue: encodeSeamValue(pub.channels[ch]),
          privateDeltaFields: [],
          message: `Run ${run.runId} wrote to undeclared public channel ${ch}`,
        });
      checkPublicValueCanonical({
        value: pub.channels[ch],
        channel: ch,
        path: chPath,
        baselineRunId,
        runId: run.runId,
        depth: 0,
        seen: new Set<object>(),
        push,
      });
    }
  }
};

const compareRunsBitIdentical = (args: {
  readonly baseline: NonInterferenceRun;
  readonly perturbed: NonInterferenceRun;
  readonly privateDeltaFields: ReadonlyArray<string>;
  readonly push: (w: NonInterferenceWitness) => void;
}): void => {
  const { baseline, perturbed, privateDeltaFields, push } = args;
  const baseOut = baseline.publicOutput;
  const pertOut = perturbed.publicOutput;
  const cmp = cm.makeCompareCtx(baseline, perturbed, privateDeltaFields, push);

  if (baseOut.amounts.cut !== pertOut.amounts.cut)
    cmp.cutOrFee("cut", baseOut.amounts.cut, pertOut.amounts.cut);
  if (baseOut.amounts.fee !== pertOut.amounts.fee)
    cmp.cutOrFee("fee", baseOut.amounts.fee, pertOut.amounts.fee);

  const checkPresence = (
    left: Record<string, unknown> | undefined,
    right: Record<string, unknown> | undefined,
    channel: string,
    fieldPath: string,
    divergence: NonInterferenceViolationCode
  ): void => {
    if ((left === undefined) === (right === undefined)) return;
    cm.pushPresencePair({
      push,
      divergence,
      channel,
      baselineRunId: baseline.runId,
      perturbedRunId: perturbed.runId,
      fieldPath,
      baselineValue: left === undefined ? "<missing>" : encodeSeamValue(left),
      perturbedValue:
        right === undefined ? "<missing>" : encodeSeamValue(right),
      privateDeltaFields,
      presenceMsg: `Optional public field ${fieldPath} presence diverged across private input perturbation`,
      divergeMsg: `Optional public field ${fieldPath} presence diverged across private input perturbation`,
    });
  };

  checkPresence(
    baseOut.amounts.additional,
    pertOut.amounts.additional,
    "amounts",
    "amounts.additional",
    "amount-divergence"
  );
  const baseExtra = baseOut.amounts.additional ?? {};
  const pertExtra = pertOut.amounts.additional ?? {};
  for (const key of cm.sortedUnionKeys(baseExtra, pertExtra)) {
    const fieldPath = formatChildPath("amounts.additional", key);
    const hasB = Rec.has(baseExtra, key);
    const hasP = Rec.has(pertExtra, key);
    if (hasB !== hasP) {
      cmp.extraPresence(
        key,
        fieldPath,
        hasB,
        hasP,
        baseExtra[key],
        pertExtra[key]
      );
      continue;
    }
    if (baseExtra[key] !== pertExtra[key])
      cmp.extraDiv(key, fieldPath, baseExtra[key] ?? "", pertExtra[key] ?? "");
  }

  for (const key of cm.sortedUnionKeys(
    baseOut.onChainState,
    pertOut.onChainState
  )) {
    const fieldPath = formatChildPath("onChainState", key);
    const hasB = Rec.has(baseOut.onChainState, key);
    const hasP = Rec.has(pertOut.onChainState, key);
    if (hasB !== hasP) {
      cmp.statePresence(
        key,
        fieldPath,
        hasB,
        hasP,
        baseOut.onChainState[key],
        pertOut.onChainState[key]
      );
      continue;
    }
    const leftVal = baseOut.onChainState[key];
    const rightVal = pertOut.onChainState[key];
    if (isNanValue(leftVal) && isNanValue(rightVal)) continue;
    const diff = compareSeamValues({
      left: leftVal,
      right: rightVal,
      policy: EXACT_SEAM_FLOAT_POLICY,
      rootPath: fieldPath,
    });
    if (diff !== undefined)
      push({
        code: "public-state-divergence",
        channel: "onChainState",
        baselineRunId: baseline.runId,
        perturbedRunId: perturbed.runId,
        fieldPath: diff.path,
        baselineValue: diff.leftEncoded,
        perturbedValue: diff.rightEncoded,
        privateDeltaFields,
        message: `Public onChainState diverged at ${diff.path}: ${diff.message}`,
      });
  }

  if (baseOut.events.length !== pertOut.events.length)
    cmp.eventCount(baseOut.events.length, pertOut.events.length);

  const minEvents = Math.min(baseOut.events.length, pertOut.events.length);
  for (let ei = 0; ei < minEvents; ei += 1) {
    const bEv = baseOut.events[ei];
    const pEv = pertOut.events[ei];
    if (bEv === undefined || pEv === undefined) continue;
    cmp.eventHeaders(ei, bEv, pEv);
    for (const pk of cm.sortedUnionKeys(bEv.payload, pEv.payload)) {
      const pPath = formatChildPath(`events[${String(ei)}].payload`, pk);
      const hasB = Rec.has(bEv.payload, pk);
      const hasP = Rec.has(pEv.payload, pk);
      if (hasB !== hasP) {
        cmp.eventPayloadPresence(
          ei,
          bEv.name,
          pk,
          pPath,
          hasB,
          hasP,
          bEv.payload[pk],
          pEv.payload[pk]
        );
        continue;
      }
      const leftVal = bEv.payload[pk];
      const rightVal = pEv.payload[pk];
      if (isNanValue(leftVal) && isNanValue(rightVal)) continue;
      const diff = compareSeamValues({
        left: leftVal,
        right: rightVal,
        policy: EXACT_SEAM_FLOAT_POLICY,
        rootPath: pPath,
      });
      if (diff !== undefined)
        push({
          code: "event-divergence",
          channel: "events",
          baselineRunId: baseline.runId,
          perturbedRunId: perturbed.runId,
          fieldPath: diff.path,
          eventIndex: ei,
          eventName: bEv.name,
          baselineValue: diff.leftEncoded,
          perturbedValue: diff.rightEncoded,
          privateDeltaFields,
          message: `Event ${String(ei)} (${bEv.name}) diverged at ${diff.path}: ${diff.message}`,
        });
    }
  }

  checkPresence(
    baseOut.channels,
    pertOut.channels,
    "channels",
    "channels",
    "channel-divergence"
  );
  const baseChannels = baseOut.channels ?? {};
  const pertChannels = pertOut.channels ?? {};
  for (const ch of cm.sortedUnionKeys(baseChannels, pertChannels)) {
    const chPath = formatChildPath("channels", ch);
    const hasB = Rec.has(baseChannels, ch);
    const hasP = Rec.has(pertChannels, ch);
    if (hasB !== hasP) {
      cmp.channelPresence(
        ch,
        chPath,
        hasB,
        hasP,
        baseChannels[ch],
        pertChannels[ch]
      );
      continue;
    }
    const leftVal = baseChannels[ch];
    const rightVal = pertChannels[ch];
    if (isNanValue(leftVal) && isNanValue(rightVal)) continue;
    const diff = compareSeamValues({
      left: leftVal,
      right: rightVal,
      policy: EXACT_SEAM_FLOAT_POLICY,
      rootPath: chPath,
    });
    if (diff !== undefined)
      push({
        code: "channel-divergence",
        channel: ch,
        baselineRunId: baseline.runId,
        perturbedRunId: perturbed.runId,
        fieldPath: diff.path,
        baselineValue: diff.leftEncoded,
        perturbedValue: diff.rightEncoded,
        privateDeltaFields,
        message: `Public channel ${ch} diverged at ${diff.path}: ${diff.message}`,
      });
  }
};

const evaluateDecoded = (
  input: NonInterferenceSeamInput
): NonInterferenceVerdict => {
  const witnesses: Array<NonInterferenceWitness> = [];
  const push = (w: NonInterferenceWitness): void => {
    witnesses.push(w);
  };
  const baseline = input.runs[0];
  const baselineRunId = baseline?.runId ?? "<none>";
  const policy = sc.parsePolicy(input.policy, baselineRunId, push);
  const ew = cm.makeEvalWitnesses(baselineRunId, push);

  if (input.runs.length < 2 || baseline === undefined) {
    ew.insufficient(input.runs.length);
    if (baseline !== undefined)
      validateSingleRun(baseline, baselineRunId, policy, push);
    return buildVerdict({
      seamId: input.seamId,
      assetId: input.assetId,
      evaluatedRuns: input.runs.length,
      baselineRunId,
      comparedPerturbations: 0,
      publicOutputDigest: null,
      witnesses,
    });
  }

  const seenRunIds = new Set<string>();
  for (const run of input.runs) {
    if (seenRunIds.has(run.runId)) ew.dupRunId(run.runId);
    else seenRunIds.add(run.runId);
    validateSingleRun(run, baselineRunId, policy, push);
  }

  const basePrivateDigest = digestSeamValue(
    "ni-private/1",
    baseline.privateInput
  );
  const seenPerturbedPrivateDigests = new Map<string, string>();
  const allPerturbedDeltaPaths = new Set<string>();
  let comparedPerturbations = 0;

  for (let i = 1; i < input.runs.length; i += 1) {
    const pert = input.runs[i];
    if (pert === undefined) continue;
    comparedPerturbations += 1;
    const pubDiff = compareSeamValues({
      left: baseline.publicInput,
      right: pert.publicInput,
      policy: EXACT_SEAM_FLOAT_POLICY,
      rootPath: "publicInput",
    });
    if (pubDiff !== undefined) ew.pubMismatch(pert.runId, pubDiff);

    const deltaFields = sc.privateDeltaFieldsOf(
      baseline.privateInput,
      pert.privateInput
    );
    for (const d of deltaFields) allPerturbedDeltaPaths.add(d);
    const pertPrivateDigest = digestSeamValue(
      "ni-private/1",
      pert.privateInput
    );
    if (deltaFields.length === 0 || pertPrivateDigest === basePrivateDigest) {
      ew.unperturbed(pert.runId, basePrivateDigest, pertPrivateDigest);
    } else {
      const priorRun = seenPerturbedPrivateDigests.get(pertPrivateDigest);
      if (priorRun !== undefined)
        ew.dupPrivate(priorRun, pert.runId, pertPrivateDigest, deltaFields);
      else seenPerturbedPrivateDigests.set(pertPrivateDigest, pert.runId);
    }
    compareRunsBitIdentical({
      baseline,
      perturbed: pert,
      privateDeltaFields: deltaFields,
      push,
    });
  }

  for (const reqPrivateField of policy.requiredPerturbedPrivateFields) {
    const covered = Arr.some(Array.from(allPerturbedDeltaPaths), (p) =>
      sc.matchesFieldPrefix(p, reqPrivateField)
    );
    if (!covered) ew.missingPrivate(reqPrivateField);
  }

  return buildVerdict({
    seamId: input.seamId,
    assetId: input.assetId,
    evaluatedRuns: input.runs.length,
    baselineRunId,
    comparedPerturbations,
    publicOutputDigest:
      witnesses.length === 0
        ? digestSeamValue(
            "non-interference-public-output/1",
            baseline.publicOutput
          )
        : null,
    witnesses,
  });
};

const evaluateUnknownNonInterference = (
  raw: unknown
): NonInterferenceVerdict => {
  const pre = sh.checkRawPublicShape(raw);
  if (pre.witnesses.length > 0)
    return refuseInput(pre.seamId, pre.assetId, pre.witnesses);
  const decoded = S.decodeUnknownResult(NonInterferenceSeamInput)(raw, strict);
  if (Result.isFailure(decoded))
    return refuseInput(pre.seamId, pre.assetId, [
      {
        code: "invalid-input",
        channel: "<input>",
        baselineRunId: "<none>",
        perturbedRunId: "<none>",
        fieldPath: "<input>",
        baselineValue: "valid NonInterferenceSeamInput",
        perturbedValue: decoded.failure.message,
        privateDeltaFields: [],
        message: `Invalid non-interference seam input: ${decoded.failure.message}`,
      },
    ]);
  return evaluateDecoded(decoded.success);
};

export const evaluateNonInterferenceSeam = (
  input: NonInterferenceSeamInput
): NonInterferenceVerdict => evaluateUnknownNonInterference(input);

export const evaluateNonInterferenceSeamJson = (
  raw: string
): NonInterferenceVerdict => {
  const parsed = parseStrictJson(raw);
  const scannedPrefix = Result.match(parsed, {
    onSuccess: () => raw,
    onFailure: ({ message, offset }) =>
      message === "Non-finite JSON number" ? Str.slice(0, offset)(raw) : "",
  });
  const inexactNumber = findInexactJsonNumber(
    Result.isFailure(parsed) && parsed.failure.code === "inexact-json-number"
      ? Str.slice(0, parsed.failure.offset)(raw)
      : scannedPrefix
  );
  if (inexactNumber !== undefined)
    return refuseInput("<input>", "<input>", [
      cm.jsonRefusalWitness(
        inexactNumber,
        "JSON number exactly representable as a safe integer or shortest round-trip decimal",
        `JSON number ${inexactNumber} loses precision; encode it as a string or IEEE-754 bits`
      ),
    ]);
  if (Result.isFailure(parsed))
    return refuseInput("<input>", "<input>", [
      cm.jsonRefusalWitness(
        parsed.failure.message,
        "strict RFC 8259 JSON",
        parsed.failure.message
      ),
    ]);
  return evaluateUnknownNonInterference(parsed.success);
};

export const verifyEquityNonInterference = (
  input: VerifyEquityNonInterferenceInput
): NonInterferenceVerdict => {
  const seamId = isNonBlankWellFormed(input.seamId) ? input.seamId : "<input>";
  const assetId = isNonBlankWellFormed(input.assetId)
    ? input.assetId
    : "<input>";
  const collected = cm.collectEquityRuns(input, (runId, privateInput, res) => ({
    runId,
    publicInput: input.publicInput,
    privateInput,
    publicOutput: cloneSeamValue(res.success),
  }));
  if (!collected.ok) return refuseInput(seamId, assetId, collected.witnesses);
  return evaluateUnknownNonInterference({
    schemaVersion: NON_INTERFERENCE_SCHEMA_VERSION,
    law: EQUITY_NON_INTERFERENCE_LAW,
    seamId: input.seamId,
    assetId: input.assetId,
    ...(input.policy === undefined ? {} : { policy: input.policy }),
    runs: collected.runs,
  });
};
