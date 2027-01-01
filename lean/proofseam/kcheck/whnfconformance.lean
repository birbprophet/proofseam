import proofseam.kcheck.whnfconformance.model
import proofseam.kcheck.whnfconformance.cases
import proofseam.kcheck.whnfconformance.codec
import proofseam.kcheck.whnfconformance.soundness

namespace Proofseam.KCheck.WhnfConformance

theorem emitted_redex_all_reduced :
    (redexCases 174).all (fun c => (whnfFuel c.table.toEnv c.fuel c.expr).isSome) = true := by
  decide

end Proofseam.KCheck.WhnfConformance
