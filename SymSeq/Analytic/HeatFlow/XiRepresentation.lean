import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SymSeq.Analytic.HeatFlow.Defs
import SymSeq.Analytic.HeatFlow.PhiCarrierLemmas
import SymSeq.Analytic.HeatFlow.PhiCarrierFull

/-!
# Xi Representation: Connection to completedRiemannZeta

The Riemann xi function `ξ(s) = (1/2)s(s−1)Λ₀(s) + 1/2` is an entire function
whose zeros correspond exactly to the nontrivial zeros of the Riemann zeta function.

We define `xi_zero_complex(z) = ξ(1/2 + iz/2)`, the restriction of the xi function
to the critical line (parametrized by z). Then:

  * `HasOnlyRealZeros xi_zero_complex` ↔ all zeros of `ξ` lie on `Re(s) = 1/2`
  * This is equivalent to the Riemann Hypothesis.

## Main results

* `riemannXi` — the entire function `ξ(s) = (1/2)s(s−1)Λ₀(s) + 1/2`
* `xi_zero_complex` — the xi function on the critical line: `z ↦ ξ(1/2 + iz/2)`
* `xi_zero_eq_riemannXi_on_half` — identification `Ξ₀(τ) = 1 · ξ(1/2 + iτ/2)`
* `completed_zeta_zero_implies_re_half` — `HasOnlyRealZeros(Ξ₀)` implies RH

## Architecture

The de Bruijn–Newman direction (D-5) is:
1. `DeBruijnNewmanConstant = 0` (barrier)
2. `Λ = 0 → HasOnlyRealZeros xi_zero_complex` (de Bruijn Theorem 13)
3. `HasOnlyRealZeros xi_zero_complex → completedRiemannZeta(s) = 0 → s.re = 1/2`

Step 2 is the content of `DeBruijnTheorem13.lean`. Step 3 is proved here.
-/

set_option autoImplicit false

noncomputable section

namespace SymSeq.XiRepresentation

open Complex Real

-- ═══════════════════════════════════════════════════════════════════
-- § 1. The Riemann xi function ξ(s)
-- ═══════════════════════════════════════════════════════════════════

/-- The Riemann xi function: `ξ(s) = (1/2)s(s−1)Λ₀(s) + 1/2` where
`Λ₀ = completedRiemannZeta₀` is the entire part of the completed zeta.
This gives an *entire* function (the poles of `Λ` at s=0,1 are canceled
by the zeros of `s(s−1)`). -/
noncomputable def riemannXi (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + 1 / 2

/-- `riemannXi` is entire. -/
theorem riemannXi_differentiable : Differentiable ℂ riemannXi := by
  unfold riemannXi
  exact ((((differentiable_const _).mul differentiable_id).mul
    (differentiable_id.sub (differentiable_const _))).mul
    differentiable_completedZeta₀).add (differentiable_const _)

/-- If `completedRiemannZeta(s) = 0` and `s ≠ 0`, `s ≠ 1`, then `riemannXi(s) = 0`.

Proof: `Λ(s) = 0` implies `Λ₀(s) = 1/s + 1/(1−s)`, so
`ξ(s) = (1/2)s(s−1)(1/s + 1/(1−s)) + 1/2 = (1/2)((s−1) − s) + 1/2 = 0`. -/
theorem riemannXi_zero_of_completedZeta_zero {s : ℂ}
    (hs : completedRiemannZeta s = 0) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannXi s = 0 := by
  unfold riemannXi
  have hΛ₀ : completedRiemannZeta₀ s = 1 / s + 1 / (1 - s) := by
    have h := completedRiemannZeta_eq s
    rw [hs] at h
    have : completedRiemannZeta₀ s - 1 / s - 1 / (1 - s) = 0 := h.symm
    rw [sub_sub] at this
    exact sub_eq_zero.mp this
  rw [hΛ₀]
  have h0 : (s : ℂ) ≠ 0 := hs0
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

/-! ## 1a. Zero transfer between `ξ` and the completed zeta -/

/-- The identity `ξ(s) = (1/2)s(s−1)Λ(s)`: our `riemannXi` equals the product of
the polynomial factor and `completedRiemannZeta`. -/
theorem riemannXi_eq_half_mul_zeta (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannXi s = (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s := by
  unfold riemannXi
  rw [completedRiemannZeta_eq]
  have h_1sub : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp [hs0, h_1sub]
  ring

/-- `riemannXi(s) = 0` implies `completedRiemannZeta(s) = 0`, for `s ≠ 0, 1`.
The polynomial factor `(1/2)s(s−1)` is nonzero, so `ξ = 0 ⟹ Λ = 0`. -/
theorem completedZeta_zero_of_riemannXi_zero {s : ℂ}
    (hξ : riemannXi s = 0) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedRiemannZeta s = 0 := by
  have heq := riemannXi_eq_half_mul_zeta s hs0 hs1
  rw [hξ] at heq
  have hne : (1 / 2 : ℂ) * s * (s - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0) hs0) (sub_ne_zero.mpr hs1)
  exact (mul_eq_zero.mp heq.symm).resolve_left hne

-- ═══════════════════════════════════════════════════════════════════
-- § 2. Xi on the critical line: Ξ₀(z) = ξ(1/2 + iz/2)
-- ═══════════════════════════════════════════════════════════════════

/-- The xi function on the critical line: `Ξ₀(z) = ξ(1/2 + iz/2)`.

This parametrization maps the question "all zeros of ξ lie on Re(s) = 1/2"
to "all zeros of Ξ₀ lie on the real axis" (i.e., `HasOnlyRealZeros xi_zero_complex`). -/
noncomputable def xi_zero_complex (z : ℂ) : ℂ :=
  riemannXi (1 / 2 + I * z / 2)

/-- **Key identification:** `Ξ₀(τ) = ξ(1/2 + iτ/2)` by definition (c = 1). -/
theorem xi_zero_eq_riemannXi_on_half :
    ∃ (c : ℝ) (_hc : c ≠ 0), ∀ (τ : ℝ),
      xi_zero_complex (↑τ) = ↑c * riemannXi (1/2 + I * ↑τ / 2) := by
  refine ⟨1, one_ne_zero, fun τ => ?_⟩
  unfold xi_zero_complex
  simp [Complex.ofReal_one]

/-- `xi_zero_complex` is entire (composition of entire functions). -/
theorem xi_zero_complex_differentiable :
    Differentiable ℂ xi_zero_complex := by
  unfold xi_zero_complex
  exact riemannXi_differentiable.comp
    ((differentiable_const _).add
      (((differentiable_const _).mul differentiable_id).div_const _))

/-- Equivalence of zeros: `Ξ₀(τ) = 0` iff `completedRiemannZeta(1/2 + iτ/2) = 0`. -/
theorem xi_zero_zero_iff_completed_zeta_zero (τ : ℝ) :
    xi_zero_complex (↑τ) = 0 ↔ completedRiemannZeta (1/2 + I * ↑τ / 2) = 0 := by
  have hs : (1 / 2 : ℂ) + I * ↑τ / 2 ≠ 0 := by
    intro heq
    have h1 := congr_arg Complex.re heq
    simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.normSq] at h1
  have hs1 : (1 / 2 : ℂ) + I * ↑τ / 2 ≠ 1 := by
    intro heq
    have h1 := congr_arg Complex.re heq
    simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.one_re, Complex.normSq] at h1
  constructor
  · intro h
    have h' : riemannXi (1 / 2 + I * ↑τ / 2) = 0 := by
      unfold xi_zero_complex at h; exact h
    exact completedZeta_zero_of_riemannXi_zero h' hs hs1
  · intro h
    have h' : riemannXi (1 / 2 + I * ↑τ / 2) = 0 :=
      riemannXi_zero_of_completedZeta_zero h hs hs1
    show xi_zero_complex (↑τ) = 0
    unfold xi_zero_complex; exact h'

/-! ## 2c. From real zeros of `Ξ₀` to the critical line -/

-- ═══════════════════════════════════════════════════════════════════
-- § 2b. Cosine integral representation of Ξ₀
-- ═══════════════════════════════════════════════════════════════════

/- **Cosine integral representation of the Riemann xi function on
the critical line (Riemann 1859, de Bruijn 1950 §2).**

For real τ, the xi function on the critical line equals the cosine
transform of the full Jacobi theta carrier:

  `Ξ₀(τ) = ∫_{ℝ} cos(τu) · Φ(|u|) du`

where `Φ(u) = 4 · Σ_{m=1}^∞ (2π²m⁴e^{9u} − 3πm²e^{5u}) e^{−πm²e^{4u}}`
is the full heat-kernel carrier (`phi_carrier`).

**Mathematical derivation:**
1. The completed zeta function has the Mellin representation:
   `Λ(s) = ∫₀^∞ [θ(t) − 1]/2 · t^{s/2} dt/t`
   where `θ(t) = Σ_{n∈ℤ} e^{−πn²t}` is the Jacobi theta function.

2. Substituting `s = 1/2 + iτ/2` and changing variables `t = e^{4u}`:
   `ξ(1/2 + iτ/2) = ∫₀^∞ Φ(u) · cos(τu) du`

3. By even extension (cos(τ·(−u)) = cos(τu) and Φ(|−u|) = Φ(|u|)):
   `ξ(1/2 + iτ/2) = ∫_{ℝ} cos(τu) · Φ(|u|) du`

**Formal status:** This identity connects the algebraic definition of
`completedRiemannZeta₀` (via Dirichlet series / functional equation)
to the integral representation via the Jacobi theta function.
Requires: Mellin representation of Λ, Jacobi theta identity, variable
substitution t = e^{4u}. The theta function identity IS in Mathlib
(`hasSum_jacobiTheta₂_term`), but the full Mellin chain is not assembled.

References:
* B. Riemann, "Über die Anzahl der Primzahlen unter einer gegebenen Grösse" (1859)
* N.G. de Bruijn, Duke Math. J. **17** (1950), §2, equation (2.3)
* H.M. Edwards, "Riemann's Zeta Function" (1974), Chapter 1

Proof: See `SymSeq.MellinCosine.xi_zero_cosine_repr_via_mellin` for the full
Mellin-chain proof (Λ₀ self-symmetry → FE folding → IBP → theta boundary). -/

-- ═══════════════════════════════════════════════════════════════════
-- § 3. `HasOnlyRealZeros(Ξ₀)` implies RH
-- ═══════════════════════════════════════════════════════════════════

/-- **The de Bruijn identification (D-5): If Ξ₀ has only real zeros,
then all zeros of `completedRiemannZeta` lie on Re(s) = 1/2.**

Proof:
1. `completedRiemannZeta(s) = 0 → riemannXi(s) = 0` (pole cancellation)
2. Set `w := −2I(s − 1/2)`, so `s = 1/2 + Iw/2`.
3. `xi_zero_complex(w) = riemannXi(s) = 0`.
4. `HasOnlyRealZeros` gives `w.im = 0`.
5. `w.im = −2(s.re − 1/2) = 0 → s.re = 1/2`.
-/
theorem completed_zeta_zero_implies_re_half
    (h_real_zeros : HasOnlyRealZeros xi_zero_complex)
    (s : ℂ)
    (hs : completedRiemannZeta s = 0)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    s.re = 1 / 2 := by
  -- riemannXi(s) = 0
  have h_xi_zero : riemannXi s = 0 := riemannXi_zero_of_completedZeta_zero hs hs0 hs1
  -- Set w := -2I(s - 1/2)
  set w := -2 * I * (s - 1 / 2) with hw_def
  -- s = 1/2 + Iw/2
  have hs_eq : s = 1 / 2 + I * w / 2 := by
    simp only [hw_def]
    have hI2 : (I : ℂ) * I = -1 := I_mul_I
    linear_combination (s - 1 / 2) * hI2
  -- xi_zero_complex(w) = riemannXi(1/2 + Iw/2) = riemannXi(s) = 0
  have h1 : xi_zero_complex w = 0 := by
    unfold xi_zero_complex
    convert h_xi_zero using 2
    exact hs_eq.symm ▸ rfl
  -- HasOnlyRealZeros gives w.im = 0
  have h2 : w.im = 0 := h_real_zeros w h1
  -- w.im = -2(s.re - 1/2)
  have h3 : w.im = 1 - 2 * s.re := by
    show (-2 * I * (s - 1 / 2)).im = 1 - 2 * s.re
    rw [show (-2 : ℂ) * I * (s - 1 / 2) = -(2 * I * s) + I from by ring]
    simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.mul_re,
               Complex.I_re, Complex.I_im]
    have hre : (2 : ℂ).re = 2 := by norm_num
    have him : (2 : ℂ).im = 0 := by norm_num
    rw [hre, him]; ring
  linarith

/--
`HasOnlyRealZeros xi_zero_complex` implies the Riemann Hypothesis.

This is the final conversion on the `Ξ` side: one first promotes a zeta zero to
a completed-zeta zero using Mathlib's Gamma-factor identity, and then applies
`completed_zeta_zero_implies_re_half` to force `Re(s) = 1 / 2`.
-/
theorem riemann_hypothesis_of_xi_zero_has_only_real_zeros
    (h_real_zeros : HasOnlyRealZeros xi_zero_complex) :
    RiemannHypothesis := by
  intro s hzeta hnontrivial hne1
  have hs0 : s ≠ 0 := by
    intro heq
    rw [heq, riemannZeta_zero] at hzeta
    norm_num at hzeta
  have hGamma : Complex.Gammaℝ s ≠ 0 := by
    intro h_eq
    rw [Complex.Gammaℝ_eq_zero_iff] at h_eq
    obtain ⟨n, hn⟩ := h_eq
    cases n with
    | zero => simp at hn; exact hs0 hn
    | succ m => exact hnontrivial ⟨m, by rw [hn]; push_cast; ring⟩
  have hcompleted : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0] at hzeta
    exact (div_eq_zero_iff.mp hzeta).resolve_right hGamma
  exact completed_zeta_zero_implies_re_half h_real_zeros s hcompleted hs0 hne1

end SymSeq.XiRepresentation
