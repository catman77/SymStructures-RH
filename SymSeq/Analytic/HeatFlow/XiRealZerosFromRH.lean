import Mathlib.NumberTheory.LSeries.RiemannZeta
import SymSeq.Analytic.HeatFlow.XiRepresentation

/-!
# Real Zeros of `Ξ₀` from RH

This file records the reverse implication from `RiemannHypothesis` to the claim
that the completed `Ξ₀` function has only real zeros. It is the clean bridge
from zeta-side RH back to the completed-xi side.
-/

set_option autoImplicit false

noncomputable section

namespace SymSeq

open Complex

/-! ## 1. RH implies critical-line control for completed-zeta zeros -/

/--
Under RH, every zero of `completedRiemannZeta` away from `0` and `1` lies on
the critical line.

The only extra case to discharge is the trivial-zero branch: the functional
equation reflects such a zero to a positive real point, where RH rules it out,
yielding a contradiction.
-/
theorem completed_zeta_zero_implies_re_half_of_riemannHypothesis
    (hRh : RiemannHypothesis)
    (s : ℂ)
    (hs : completedRiemannZeta s = 0)
    (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) :
    s.re = 1 / 2 := by
  by_cases htriv : ∃ n : ℕ, s = -2 * (↑n + 1)
  · rcases htriv with ⟨n, rfl⟩
    set t : ℂ := 1 - (-2 * (↑n + 1 : ℂ))
    have ht_eq : t = (2 * n + 3 : ℂ) := by
      simp [t]
      ring
    have hs_one_sub : completedRiemannZeta t = 0 := by
      simpa [t] using (completedRiemannZeta_one_sub (-2 * (↑n + 1 : ℂ))).trans hs
    have ht0 : t ≠ 0 := by
      rw [ht_eq]
      intro h
      have hre := congrArg Complex.re h
      have hre' : (2 : ℝ) * n + 3 = 0 := by simpa using hre
      nlinarith
    have hzeta_t : riemannZeta t = 0 := by
      rw [riemannZeta_def_of_ne_zero ht0, hs_one_sub]
      simp
    have hnontriv_t : ¬∃ m : ℕ, t = -2 * (↑m + 1) := by
      intro h
      rcases h with ⟨m, hm⟩
      have hre := congrArg Complex.re hm
      rw [ht_eq] at hre
      have hre' := hre
      norm_num at hre'
      nlinarith
    have ht1 : t ≠ 1 := by
      rw [ht_eq]
      intro h
      have hre := congrArg Complex.re h
      have hre' : (2 : ℝ) * n + 3 = 1 := by simpa using hre
      nlinarith
    have hre_half : t.re = 1 / 2 :=
      hRh t hzeta_t hnontriv_t ht1
    have : False := by
      rw [ht_eq] at hre_half
      have hre' : (2 : ℝ) * n + 3 = 1 / 2 := by simpa using hre_half
      nlinarith
    exact False.elim this
  · have hzeta : riemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs0, hs]
      simp
    exact hRh s hzeta htriv hs1

/-! ## 2. Reverse bridge from RH back to `Ξ₀` -/

/--
The Riemann Hypothesis implies that `XiRepresentation.xi_zero_complex` has
only real zeros.

Starting from a zero `z` of `Ξ₀`, the proof rewrites it as a zero of
`riemannXi` at `s = 1/2 + iz/2`, transfers that to a zero of the completed
zeta, and then invokes the previous theorem to conclude `z.im = 0`.
-/
theorem xi_zero_has_only_real_zeros_of_riemannHypothesis
    (hRh : RiemannHypothesis) :
    HasOnlyRealZeros XiRepresentation.xi_zero_complex := by
  intro z hz
  set s : ℂ := 1 / 2 + I * z / 2
  have hs_zero : XiRepresentation.riemannXi s = 0 := by
    simpa [s, XiRepresentation.xi_zero_complex] using hz
  have hs0 : s ≠ 0 := by
    intro hs0_eq
    have hzero : XiRepresentation.riemannXi 0 = 0 := by
      simpa [s, hs0_eq] using hs_zero
    have hzero_val : XiRepresentation.riemannXi 0 = (1 / 2 : ℂ) := by
      unfold XiRepresentation.riemannXi
      norm_num
    rw [hzero_val] at hzero
    norm_num at hzero
  have hs1 : s ≠ 1 := by
    intro hs1_eq
    have hone : XiRepresentation.riemannXi 1 = 0 := by
      simpa [s, hs1_eq] using hs_zero
    have hone_val : XiRepresentation.riemannXi 1 = (1 / 2 : ℂ) := by
      unfold XiRepresentation.riemannXi
      norm_num
    rw [hone_val] at hone
    norm_num at hone
  have hcompleted : completedRiemannZeta s = 0 :=
    XiRepresentation.completedZeta_zero_of_riemannXi_zero hs_zero hs0 hs1
  have hs_re_half : s.re = 1 / 2 :=
    completed_zeta_zero_implies_re_half_of_riemannHypothesis hRh s hcompleted hs0 hs1
  have hs_re_formula : s.re = 1 / 2 - z.im / 2 := by
    have hmul : (I * z / 2).re = -z.im / 2 := by
      simp [div_eq_mul_inv, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    calc
      s.re = (1 / 2 : ℂ).re + (I * z / 2).re := by
        simp [s, Complex.add_re]
      _ = 1 / 2 + (-z.im / 2) := by simp [hmul]
      _ = 1 / 2 - z.im / 2 := by ring
  linarith [hs_re_half, hs_re_formula]

end SymSeq
