import { registerAuditCoverageTests } from "./trace-revisit/audit-coverage.fake.ts";
import { registerCliAndDiffTests } from "./trace-revisit/cli-and-diff.fake.ts";
import { registerEdgeCasesAndEntrypointTests } from "./trace-revisit/edge-cases-and-entrypoints.fake.ts";

registerAuditCoverageTests();
registerCliAndDiffTests();
registerEdgeCasesAndEntrypointTests();
