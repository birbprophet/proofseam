import proofseam.kcheck.session.codec

namespace Proofseam.KCheck.Session

open Proofseam.KCheck

theorem vectors_length (seed : Nat) : (vectors seed).length = 88 := by simp only [vectors, List.length_map, structuredVectors_length]

end Proofseam.KCheck.Session
