import { registerCompileCacheTests } from "./lean-services/compile-cache.fake.ts";
import { registerFixtureBuildTests } from "./lean-services/fixture-builds.fake.ts";
import { registerSnapshotAndOutputTests } from "./lean-services/snapshot-and-outputs.fake.ts";

registerCompileCacheTests();
registerFixtureBuildTests();
registerSnapshotAndOutputTests();
