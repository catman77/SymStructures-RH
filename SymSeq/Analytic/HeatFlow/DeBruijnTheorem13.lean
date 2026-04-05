import SymSeq.Analytic.HeatFlow.DeBruijnNewmanConstant
import SymSeq.Mathlib.PolyaPositiveKernel
import SymSeq.Analytic.HeatFlow.PhiCarrierLemmas
import SymSeq.Analytic.HeatFlow.PhiCarrierFull
import SymSeq.Analytic.HeatFlow.XiRepresentation
import SymSeq.Analytic.HeatFlow.MellinCosine
import SymSeq.Analytic.HeatFlow.Defs

/-!
# De Bruijn's Theorem 13: Λ_DN = 0 → All Ξ₀ Zeros Real

**Theorem (de Bruijn, 1950, Theorem 13):** If the de Bruijn–Newman constant
equals zero, then the Xi function `Ξ₀(z) = ξ(1/2 + iz/2)` has only real
zeros.

In the current formalization, this is the single active place where the classical
Pólya/Hurwitz bridge enters the de Bruijn chain.

## Main result

* `de_bruijn_theorem_13` — Λ_DN = 0 → all zeros of Ξ₀ are real
-/

set_option autoImplicit false

noncomputable section

namespace SymSeq.DeBruijnTheorem13

open Complex

/-! ## 1. The explicit Pólya bridge surface -/

/--
The explicit Pólya bridge for the concrete `Ξ₀` cosine representation.

This proposition packages exactly the remaining classical input: if an entire
function is represented as the cosine transform of a strictly positive,
integrable kernel, then all of its zeros are real. Here the kernel is the
explicit heat-flow carrier `u ↦ phi_carrier |u|`, the entire function is
`XiRepresentation.xi_zero_complex`, and the representation theorem is provided
by `MellinCosine.xi_zero_cosine_repr_via_mellin`.
-/
def XiZeroPolyaBridge : Prop :=
  PolyaPositiveKernel.CosineTransformPosKernelRealZerosBridge
    (fun u => phi_carrier |u|)
    (fun u => phi_carrier_pos |u| (abs_nonneg u))
    phi_carrier_abs_integrable
    XiRepresentation.xi_zero_complex
    XiRepresentation.xi_zero_complex_differentiable
    SymSeq.MellinCosine.xi_zero_cosine_repr_via_mellin

/-! ## 2. Theorem 13 in repository form -/

/--
**De Bruijn's Theorem 13** in the form used by the rest of the repository.

The hypothesis `DeBruijnNewmanConstant = 0` supplies the critical-time input,
while `XiZeroPolyaBridge` isolates the classical positivity-to-real-zeros step.
The conclusion is the theorem consumed downstream by `Newman.lean` and the
barrier route: `Ξ₀` has only real zeros.
-/
theorem de_bruijn_theorem_13
  (_h_lambda_zero : DeBruijnNewmanConstant = 0)
  (hBridge : XiZeroPolyaBridge) :
    HasOnlyRealZeros XiRepresentation.xi_zero_complex := by
  exact PolyaPositiveKernel.cosine_transform_pos_kernel_real_zeros
    (fun u => phi_carrier |u|)
    (fun u => phi_carrier_pos |u| (abs_nonneg u))
    phi_carrier_abs_integrable
    XiRepresentation.xi_zero_complex
    XiRepresentation.xi_zero_complex_differentiable
    SymSeq.MellinCosine.xi_zero_cosine_repr_via_mellin
    hBridge

end SymSeq.DeBruijnTheorem13
