import { registerArrivalAndGitTests } from "./specs-anchors-git/arrivals-and-git.fake.ts";
import { registerFormalProbeTests } from "./specs-anchors-git/formal-probe.fake.ts";
import { registerGuardAndTaskTests } from "./specs-anchors-git/guard-and-tasks.fake.ts";
import { registerRuntimeSkipTests } from "./specs-anchors-git/runtime-skips.fake.ts";

registerArrivalAndGitTests();
registerGuardAndTaskTests();
registerRuntimeSkipTests();
registerFormalProbeTests();
