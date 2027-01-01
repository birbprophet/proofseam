import { registerCoreParityTests } from "./config-parity-seam/core-parity.fake.ts";
import { registerFailClosedTests } from "./config-parity-seam/fail-closed.fake.ts";
import { registerRustTsCanonicalTests } from "./config-parity-seam/rust-ts-canonical.fake.ts";
import { registerSchemaAndLeanTests } from "./config-parity-seam/schema-and-lean.fake.ts";
import { registerSecurityHardeningTests } from "./config-parity-seam/security-hardening.fake.ts";
import { registerWireEnumTests } from "./config-parity-seam/wire-enums.fake.ts";

registerCoreParityTests();
registerFailClosedTests();
registerSchemaAndLeanTests();
registerRustTsCanonicalTests();
registerSecurityHardeningTests();
registerWireEnumTests();
