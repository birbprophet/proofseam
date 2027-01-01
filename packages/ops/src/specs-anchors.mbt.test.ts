import { registerRetirementAndProbeTests } from "./specs-anchors/retirements-and-probes.fake.ts";
import { registerTriplesAndManifestTests } from "./specs-anchors/triples-and-manifest.fake.ts";
import { registerWorkflowAndEventTests } from "./specs-anchors/workflow-and-events.fake.ts";

registerTriplesAndManifestTests();
registerWorkflowAndEventTests();
registerRetirementAndProbeTests();
