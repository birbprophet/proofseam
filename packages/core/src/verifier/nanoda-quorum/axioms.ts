import * as S from "effect/Schema";

export const NanodaAxiomConfig = S.Struct({
  permitted_axioms: S.Tuple([
    S.Literal("propext"),
    S.Literal("Classical.choice"),
    S.Literal("Quot.sound"),
  ]),
  unpermitted_axiom_hard_error: S.Literal(true),
});
export const NANODA_STRICT_AXIOM_CONFIG = Object.freeze(
  NanodaAxiomConfig.make({
    permitted_axioms: ["propext", "Classical.choice", "Quot.sound"],
    unpermitted_axiom_hard_error: true,
  })
);
Object.freeze(NANODA_STRICT_AXIOM_CONFIG.permitted_axioms);
export const formatNanodaAxiomConfig = () =>
  S.encodeSync(S.fromJsonString(NanodaAxiomConfig))(NANODA_STRICT_AXIOM_CONFIG);
const PERMITTED = new Set<string>(NANODA_STRICT_AXIOM_CONFIG.permitted_axioms);
export const permitted = (name: string) => PERMITTED.has(name);
