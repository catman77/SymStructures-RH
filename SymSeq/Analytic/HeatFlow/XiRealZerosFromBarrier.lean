import SymSeq.Analytic.Barrier.RH
import SymSeq.Analytic.HeatFlow.XiRealZerosFromRH

/-!
# Real Zeros of `Ξ₀` from the Barrier Route

This file composes the barrier proof of RH with the general theorem turning RH
into a real-zero statement for `XiRepresentation.xi_zero_complex`.
-/

set_option autoImplicit false

noncomputable section

namespace SymSeq

/-! ## 1. Barrier-to-`Ξ₀` composition -/

/--
The barrier route implies that `Ξ₀` has only real zeros.

This is the clean composition point between the RH-facing barrier endpoint and
the general `RH -> HasOnlyRealZeros XiRepresentation.xi_zero_complex`
implication proved on the `Ξ` side.
-/
theorem xi_zero_has_only_real_zeros_from_barrier :
    DeBruijnTheorem13.XiZeroPolyaBridge →
    HasOnlyRealZeros XiRepresentation.xi_zero_complex :=
  fun hBridge => xi_zero_has_only_real_zeros_of_riemannHypothesis (riemannHypothesis hBridge)

end SymSeq
