import { registerDedupSeveritySign } from "./cache-scope-key-seam/dedup-severity-sign.fake.ts";
import { registerPermutationInvariance } from "./cache-scope-key-seam/permutation-invariance.fake.ts";
import { registerSourceVerification } from "./cache-scope-key-seam/source-verification.fake.ts";
import {
  registerFailClosedInputs,
  registerTemplatesAndDelimiters,
} from "./cache-scope-key-seam/templates-and-fail-closed.fake.ts";
import { registerValidAndDiscriminators } from "./cache-scope-key-seam/valid-and-discriminators.fake.ts";

registerValidAndDiscriminators();
registerTemplatesAndDelimiters();
registerDedupSeveritySign();
registerSourceVerification();
registerFailClosedInputs();
registerPermutationInvariance();
