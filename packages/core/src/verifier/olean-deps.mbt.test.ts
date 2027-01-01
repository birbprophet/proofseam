import { registerPinsAndAuditTests } from "./olean-deps/pins-and-audit.fake.ts";
import { registerPolicyAndDirTests } from "./olean-deps/policy-and-dirs.fake.ts";
import { registerStagingAndClosureTests } from "./olean-deps/staging-and-closure.fake.ts";

registerPolicyAndDirTests();
registerStagingAndClosureTests();
registerPinsAndAuditTests();
