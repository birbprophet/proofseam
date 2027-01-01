import { registerBindingAndTacticTests } from "./driver-catch-guard/bindings-and-tactics.fake.ts";
import { registerClauseAndLayoutTests } from "./driver-catch-guard/clauses-and-layout.fake.ts";
import { registerCommandAndAuditTests } from "./driver-catch-guard/commands-and-audit.fake.ts";
import { registerHandlerAndSampleTests } from "./driver-catch-guard/handlers-and-samples.fake.ts";

registerHandlerAndSampleTests();
registerBindingAndTacticTests();
registerClauseAndLayoutTests();
registerCommandAndAuditTests();
