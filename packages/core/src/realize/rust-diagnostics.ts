export {
  classifyAuditIssue,
  classifyRustCompilerDiagnostics,
} from "./rust-diagnostics/classify.ts";
export {
  analyzeCrateDeadCode,
  type DeadCodeAnalysisInput,
} from "./rust-diagnostics/dead-code.ts";
export {
  codeDiag,
  CrateDiagnostic,
  CrateDiagnosticCategory,
  CrateDiagnosticCode,
  type CrateDiagnosticInput,
  CrateDiagnosticSeverity,
  CrateDiagnosticVisibility,
  makeCrateDiagnostic,
  schemaErrorDiagnostic,
  sortCrateDiagnostics,
} from "./rust-diagnostics/schema.ts";
