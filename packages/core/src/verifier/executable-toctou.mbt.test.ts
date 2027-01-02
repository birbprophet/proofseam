import { registerModelAndDriverTests } from "./executable-toctou/model-and-driver.fake.ts";
import { registerSwapAndMountTests } from "./executable-toctou/swap-and-mount.fake.ts";

registerSwapAndMountTests();
registerModelAndDriverTests();
