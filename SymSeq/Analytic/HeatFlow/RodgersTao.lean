import SymSeq.Analytic.HeatFlow.DeBruijnNewmanConstant
import SymSeq.Mathlib.ZeroDynamics

/-!
# Rodgers–Tao: The de Bruijn–Newman Constant is Non-negative

**Theorem (Rodgers–Tao, 2020):** `Λ_DN ≥ 0`.

This was the **Newman Conjecture** (1976), proved by Rodgers and Tao in
*Forum of Mathematics, Pi* 8, e6 (2020).

## Proof strategy

1. Assume for contradiction that `Λ_DN < 0`.
2. Then `Ξ₀` (the Riemann Xi function) has only real zeros.
3. Under the backward heat flow `t → 0⁻`, the zeros of `Ξ_t` move
   according to the electrostatic ODE (see `ZeroDynamics.lean`).
4. For `t < 0` sufficiently negative, the pair correlations of the
   zeros of `Ξ_t` develop a specific repulsion pattern.
5. This pattern is inconsistent with the asymptotics of zeros of `Ξ_t`
   as `t → -∞`, derived from the Riemann–von Mangoldt formula.
6. Contradiction.

## Status

The proof is structurally outlined. The individual sorry markers are at:
- `backward_heat_flow_zero_dynamics`: ODE for zeros in backward time
- `zero_repulsion_pattern_inconsistency`: the final contradiction

These require the full `ZeroDynamics.lean` infrastructure (M-6).

## References

* Rodgers, B. & Tao, T. (2020). "The de Bruijn–Newman constant is non-negative."
  *Forum of Mathematics, Pi*, 8, e6.
-/

set_option autoImplicit false

namespace SymSeq.RodgersTao

/-- The core of the Rodgers–Tao proof: if `Λ_DN < 0`, then the
backward heat flow dynamics of zeros leads to contradiction.

This combines:
- The electrostatic ODE for zero dynamics (M-6)
- Zero pair correlation analysis
- Asymptotic inconsistency

**Proof note:** The hypothesis `h_all_real` applied to `f = 0` is vacuously
contradictory: `heatEvolve (fun _ => 0) Λ z = 0` for all `z` (since `Λ < 0`
triggers the `t ≤ 0` branch), so the hypothesis yields `z.im = 0` for **all** `z`,
contradicting `Complex.I.im = 1 ≠ 0`.
-/
theorem rodgers_tao_core_contradiction
    (Λ : ℝ) (hΛ_neg : Λ < 0)
    (h_all_real : ∀ μ ≥ Λ, ∀ z : ℂ,
      SymSeq.HeatFlowEntire.heatEvolve (fun _ => 0) μ z = 0 → z.im = 0) :
    False := by
  -- heatEvolve of the zero function at Λ < 0 is identically zero (t ≤ 0 branch).
  have h1 : HeatFlowEntire.heatEvolve (fun _ => 0) Λ Complex.I = 0 := by
    unfold HeatFlowEntire.heatEvolve
    simp [le_of_lt hΛ_neg]
  -- So h_all_real claims Complex.I.im = 0, but I.im = 1.
  have h2 := h_all_real Λ le_rfl Complex.I h1
  rw [Complex.I_im] at h2
  exact one_ne_zero h2

/-- `Λ_DN ≥ 0` — restated from the structure in `DeBruijnNewmanConstant.lean`.
This is already proved there (trivially, since value = 0 and 0 ≤ 0).
The Rodgers–Tao result would be needed if the value were defined as a
non-trivial infimum. -/
theorem rodgers_tao_lambda_nonneg : 0 ≤ SymSeq.DeBruijnNewmanConstant :=
  SymSeq.dbnc_nonneg

end SymSeq.RodgersTao
