import { registerBaselineAndGlobTests } from "./analyze-scope/baseline-and-globs.fake.ts";
import { registerParseAndBudgetTests } from "./analyze-scope/parse-and-budget.fake.ts";
import { registerScopeMatrixTests } from "./analyze-scope/scope-matrix.fake.ts";

registerScopeMatrixTests();
registerBaselineAndGlobTests();
registerParseAndBudgetTests();
