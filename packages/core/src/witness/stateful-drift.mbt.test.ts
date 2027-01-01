import { registerKeyedIsolationTests } from "./stateful-drift/keyed-isolation.fake.ts";
import { registerLatchedPropertyTests } from "./stateful-drift/latched-property.fake.ts";
import { registerSchemaAndEdgeCaseTests } from "./stateful-drift/schema-and-edge-cases.fake.ts";

registerKeyedIsolationTests();
registerLatchedPropertyTests();
registerSchemaAndEdgeCaseTests();
