import { registerEnvOrderAndCliTests } from "./trace-declared-runner/env-order-and-cli.fake.ts";
import { registerRunnerAndFaultTests } from "./trace-declared-runner/runner-and-faults.fake.ts";

registerRunnerAndFaultTests();
registerEnvOrderAndCliTests();
