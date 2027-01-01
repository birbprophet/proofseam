import { registerGovernanceTests } from "./contract-lock/governance.fake.ts";
import { registerManifestDiffAndDogfoodTests } from "./contract-lock/manifest-diff-dogfood.fake.ts";
import { registerPermissionsAndKeysTests } from "./contract-lock/permissions-and-keys.fake.ts";
import { registerWorkflowEvalTests } from "./contract-lock/workflow-eval.fake.ts";

registerPermissionsAndKeysTests();
registerWorkflowEvalTests();
registerManifestDiffAndDogfoodTests();
registerGovernanceTests();
