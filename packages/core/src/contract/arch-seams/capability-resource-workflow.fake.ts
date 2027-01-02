import { registerCapabilityIsolationTests } from "./capability-resource-workflow/capability-isolation.fake.ts";
import { registerResourceRegistryTests } from "./capability-resource-workflow/resource-registry.fake.ts";
import { registerWorkflowFfiTests } from "./capability-resource-workflow/workflow-ffi.fake.ts";

export const registerCapabilityResourceWorkflowTests = () => {
  registerCapabilityIsolationTests();
  registerResourceRegistryTests();
  registerWorkflowFfiTests();
};
