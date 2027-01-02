import { registerCapabilityResourceWorkflowTests } from "./arch-seams/capability-resource-workflow.fake.ts";
import { registerSpecAndCrossLangTests } from "./arch-seams/spec-and-cross-lang.fake.ts";
import { registerTomlAndHardeningTests } from "./arch-seams/toml-and-hardening.fake.ts";

registerSpecAndCrossLangTests();
registerCapabilityResourceWorkflowTests();
registerTomlAndHardeningTests();
