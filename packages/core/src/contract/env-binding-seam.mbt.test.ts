import {
  registerDuplicateInvariance,
  registerJsonHazards,
} from "./env-binding-seam/json-hazards-and-duplicates.fake.ts";
import { registerLayerFaults } from "./env-binding-seam/layer-faults.fake.ts";
import { registerSourceVerification } from "./env-binding-seam/source-verification.fake.ts";
import {
  registerDefaultExpressions,
  registerValidMatrices,
} from "./env-binding-seam/valid-and-defaults.fake.ts";

registerValidMatrices();
registerLayerFaults();
registerDefaultExpressions();
registerSourceVerification();
registerJsonHazards();
registerDuplicateInvariance();
