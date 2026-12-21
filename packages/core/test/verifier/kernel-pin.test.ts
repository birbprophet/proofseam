import { assert, describe, it } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";

const drvRe = (pin: V.KernelPin) => new RegExp(`^${pin.driverVersionSrc}$`);
const rejects = (toolchain: string) => {
  let caught: unknown;
  try {
    V.deriveKernelPin(toolchain);
  } catch (e) {
    caught = e;
  }
  assert.instanceOf(caught, V.VerifierError, toolchain);
  assert.include(
    String((caught as Error).message),
    "Invalid Lean toolchain pin"
  );
};

describe("kernel pin derivation", () => {
  it("derives every kernel identity from the pinned toolchain", () => {
    const pin = V.deriveKernelPin("leanprover/lean4:v4.36.0");
    assert.deepStrictEqual(pin, {
      toolchain: "leanprover/lean4:v4.36.0",
      version: "4.36.0",
      driverVersionSrc: "DRV:4\\.36\\.0",
      startMarker: "START:4.36.0",
      elanBinDir: "toolchains/leanprover--lean4---v4.36.0/bin",
    });
    assert.isTrue(drvRe(pin).test("DRV:4.36.0"));
    assert.isFalse(drvRe(pin).test("DRV:4x36x0"));
  });

  it("keeps the module pin as the single source for exported identity", () => {
    assert.deepStrictEqual(
      V.KERNEL_PIN,
      V.deriveKernelPin(V.KERNEL_PIN.toolchain)
    );
  });

  it("follows a bumped toolchain without stale literals", () => {
    const pin = V.deriveKernelPin("leanprover/lean4:v4.37.1");
    assert.strictEqual(pin.version, "4.37.1");
    assert.strictEqual(pin.startMarker, "START:4.37.1");
    assert.strictEqual(
      pin.elanBinDir,
      "toolchains/leanprover--lean4---v4.37.1/bin"
    );
    assert.isTrue(drvRe(pin).test("DRV:4.37.1"));
    assert.isFalse(drvRe(pin).test("DRV:4.36.0"));
    assert.isFalse(drvRe(pin).test("DRV:4X37X1"));
  });

  it("supports release candidate pins", () => {
    const pin = V.deriveKernelPin("leanprover/lean4:v4.38.0-rc2");
    assert.strictEqual(pin.version, "4.38.0-rc2");
    assert.strictEqual(
      pin.elanBinDir,
      "toolchains/leanprover--lean4---v4.38.0-rc2/bin"
    );
    assert.isTrue(drvRe(pin).test("DRV:4.38.0-rc2"));
  });

  it("fails closed on malformed toolchain pins", () => {
    for (const t of [
      "",
      "leanprover/lean4:4.36.0",
      "leanprover/lean4v4.36.0",
      "leanprover/lean4:v4.36",
      "leanprover/lean4:v4.36.0.1",
      "leanprover/lean4:v4.36.0/../../bin",
      "../leanprover/lean4:v4.36.0",
      "leanprover/lean4:v4..36.0",
      " leanprover/lean4:v4.36.0",
      "leanprover/lean4:v4.36.0 ",
      "leanprover/lean4:v4.36.0\n",
      "leanprover/lean4: v4.36.0",
      "leanprover/lean4:v4.3a.0",
      "leanprover/lean4:v4.36.0+x",
      "other/lean4:v4.36.0",
      "leanprover/lean4:nightly",
    ])
      rejects(t);
  });
});
