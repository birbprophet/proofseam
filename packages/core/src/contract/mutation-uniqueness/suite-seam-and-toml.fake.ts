import { registerSeamMutationsSuite } from "./suite-seam-mutations.fake.ts";
import { registerSeamTomlSuite } from "./suite-seam-toml.fake.ts";

export const registerSeamAndTomlSuite = (): void => {
  registerSeamMutationsSuite();
  registerSeamTomlSuite();
};
