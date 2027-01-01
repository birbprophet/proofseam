import { registerGovernanceEditTests } from "./lock-command/governance-edits.fake.ts";
import { registerGovernancePinningTests } from "./lock-command/governance-pinning.fake.ts";
import { registerOptionsAndRefusalTests } from "./lock-command/options-and-refusals.fake.ts";
import { registerUpdateAndTamperTests } from "./lock-command/update-and-tamper.fake.ts";

registerOptionsAndRefusalTests();
registerUpdateAndTamperTests();
registerGovernancePinningTests();
registerGovernanceEditTests();
