import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.MellinInversion
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SymSeq.Analytic.HeatFlow.Defs
import SymSeq.Analytic.HeatFlow.PhiCarrierLemmas
import SymSeq.Analytic.HeatFlow.PhiCarrierFull
import SymSeq.Analytic.HeatFlow.XiRepresentation
import SymSeq.Analytic.HeatFlow.ThetaBoundary

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mellin-to-Cosine Chain for the Riemann Xi Function

This file builds the Mellin integral representation of the Riemann xi
function, connecting `completedRiemannZeta₀` to a cosine integral
via the Jacobi theta function.

## Mathematical overview

The completed zeta is defined via the abstract FE-pair framework:
  `completedRiemannZeta₀(s) = Λ₀(s/2) / 2`
where `Λ₀ = mellin(f_modif)` and `f_modif` is a modified version of
`evenKernel 0 = jacobiTheta₂(0, I·x)`.

At `s = 1/2 + iτ/2`, we show that `riemannXi(s)` equals a cosine
integral of the Jacobi theta carrier.

## Strategy

We work with the **entire** function `Λ₀` (not `Λ`) because:
- `Λ₀(s) = mellin(f_modif)(s)` converges for ALL s
- `f_modif` has rapid decay at 0 and ∞
- No convergence boundary issues

The chain is:
1. `completedRiemannZeta₀(s)` = `Λ₀(s/2)/2` (rfl)
2. `riemannXi(s) = (1/2)s(s-1)Λ₀(s/2)/2 + 1/2`
3. For `s = 1/2+iτ/2`: the Mellin integral + prefactor = cosine integral

## References

* N.G. de Bruijn, Duke Math. J. 17 (1950), §2
* H.M. Edwards, Riemann's Zeta Function (1974), Ch. 1
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

open Complex Real MeasureTheory Set Filter Topology HurwitzZeta

namespace SymSeq.MellinCosine

-- ═══════════════════════════════════════════════════════════════════
-- § 1. The FE-pair for the Riemann zeta
-- ═══════════════════════════════════════════════════════════════════

/-- The weak FE-pair for the Riemann zeta (a = 0). -/
private abbrev P : WeakFEPair ℂ := hurwitzEvenFEPair (0 : UnitAddCircle)

/-- The strong FE-pair derived from P. -/
private abbrev PS : StrongFEPair ℂ := P.toStrongFEPair

-- ═══════════════════════════════════════════════════════════════════
-- § 2. Definitional chain: completedRiemannZeta₀ = Λ₀(s/2)/2
-- ═══════════════════════════════════════════════════════════════════

/-- The completed Riemann zeta function (pole-free) equals
the FE-pair's Λ₀ evaluated at s/2, divided by 2.
This is definitional in Mathlib. -/
theorem completedRiemannZeta₀_eq_Λ₀ (s : ℂ) :
    completedRiemannZeta₀ s = P.Λ₀ (s / 2) / 2 := rfl

/-- Λ₀ = mellin(f_modif). Also definitional. -/
theorem Λ₀_eq_mellin_f_modif (s : ℂ) :
    P.Λ₀ s = mellin P.f_modif s := rfl

-- ═══════════════════════════════════════════════════════════════════
-- § 3. Mellin convergence for PS (strong FE-pair)
-- ═══════════════════════════════════════════════════════════════════

/-- The Mellin transform of PS.f converges for ALL s. -/
theorem PS_mellin_converges (s : ℂ) : MellinConvergent PS.f s :=
  (PS.hasMellin s).1

/-- PS.Λ(s) = mellin(PS.f)(s) for all s. -/
theorem PS_Λ_eq_mellin (s : ℂ) : PS.Λ s = mellin PS.f s := rfl

-- ═══════════════════════════════════════════════════════════════════
-- § 4. The theta function at a=0
-- ═══════════════════════════════════════════════════════════════════

/-- At a=0, evenKernel and cosKernel coincide. -/
theorem evenKernel_zero_eq_cosKernel_zero (x : ℝ) :
    evenKernel (0 : UnitAddCircle) x = cosKernel (0 : UnitAddCircle) x := by
exact congr_fun evenKernel_eq_cosKernel_of_zero x

-- ═══════════════════════════════════════════════════════════════════
-- § 5. Algebraic reduction: riemannXi at 1/2+iτ/2
-- ═══════════════════════════════════════════════════════════════════

/-- The polynomial prefactor `(1/2)s(s-1)` at `s = 1/2 + I·τ/2` equals
`-(1 + τ²)/8`. This is a pure complex-algebra identity. -/
theorem prefactor_at_half_plus_itau (τ : ℂ) :
    (1 / 2 : ℂ) * (1 / 2 + I * τ / 2) * (1 / 2 + I * τ / 2 - 1) =
    -(1 + τ ^ 2) / 8 := by
  have hI2 : (I : ℂ) ^ 2 = -1 := by rw [sq, I_mul_I]
  ring_nf
  rw [hI2]
  ring

/-- **Algebraic reduction**: `riemannXi` at the critical line in terms of the
Mellin integral.

`ξ(1/2+iτ/2) = -(1+τ²)/16 · mellin(f_modif)(1/4+iτ/4) + 1/2`

Note: the factor 16 = 2·8 comes from: `(1/2)·s·(s-1) = -(1+τ²)/8` and
`completedRiemannZeta₀(s) = mellin(f_modif)(s/2)/2`, giving an extra `/2`.

This is completely algebraic — no integral manipulation required. -/
theorem riemannXi_at_half_eq_mellin (τ : ℂ) :
    XiRepresentation.riemannXi (1 / 2 + I * τ / 2) =
    -(1 + τ ^ 2) / 16 * mellin P.f_modif (1 / 4 + I * τ / 4) + 1 / 2 := by
  unfold XiRepresentation.riemannXi
  -- completedRiemannZeta₀(s) = mellin(f_modif)(s/2)/2 (rfl chain)
  change (1 / 2 : ℂ) * (1 / 2 + I * τ / 2) * ((1 / 2 + I * τ / 2) - 1) *
      (mellin P.f_modif ((1 / 2 + I * τ / 2) / 2) / 2) + 1 / 2 = _
  have h_s_half : (1 / 2 + I * τ / 2) / 2 = (1 / 4 + I * τ / 4 : ℂ) := by ring
  rw [h_s_half]
  have hpre := prefactor_at_half_plus_itau τ
  set M := mellin P.f_modif (1 / 4 + I * τ / 4)
  -- LHS = (1/2)(1/2+iτ/2)(-1/2+iτ/2) · M/2 + 1/2
  --     = -(1+τ²)/8 · M/2 + 1/2
  --     = -(1+τ²)/16 · M + 1/2
  -- Need to show this equals -(1+τ²)/16 · M + 1/2 ✓
  linear_combination M / 2 * hpre

/-- The xi function on the critical line equals the Mellin reduction. -/
theorem xi_zero_complex_eq_mellin (τ : ℂ) :
    XiRepresentation.xi_zero_complex τ =
    -(1 + τ ^ 2) / 16 * mellin P.f_modif (1 / 4 + I * τ / 4) + 1 / 2 :=
  riemannXi_at_half_eq_mellin τ

-- ═══════════════════════════════════════════════════════════════════
-- § 6. Functional equation
-- ═══════════════════════════════════════════════════════════════════

/-- The completed zeta satisfies the functional equation `Λ₀(1-s) = Λ₀(s)`.
This is the pole-free version (from Mathlib). -/
theorem completedRiemannZeta₀_functional_eq (s : ℂ) :
    completedRiemannZeta₀ (1 - s) = completedRiemannZeta₀ s :=
  completedRiemannZeta₀_one_sub s

-- ═══════════════════════════════════════════════════════════════════
-- § 7. Self-symmetry of Λ₀ and Mellin-to-cosine bridge
-- ═══════════════════════════════════════════════════════════════════

/-
**Strategy for proving `xi_zero_cosine_repr`:**

The completed zeta satisfies the functional equation `Λ₀(k-s) = ε·Λ₀^sym(s)`.
For `hurwitzEvenFEPair(0)`, `k = 1/2`, `ε = 1`, and the pair is self-dual
(`evenKernel(0) = cosKernel(0)`), so `Λ₀(1/2-s) = Λ₀(s)`.

This means at `s = 1/4 + iτ/4`:
  `Λ₀(1/4 - iτ/4) = Λ₀(1/4 + iτ/4)`

In other words, `Λ₀(1/4 + it)` is real-valued for real t (since
conj(mellin) at conj(s) gives the conjugate when f is real-valued).

The steps:
1. Self-symmetry: `Λ₀(1/2-s) = Λ₀(s)` for `hurwitzEvenFEPair(0)`
2. Combined with complex conjugation: `Λ₀(1/4+it)` is real for real t
3. Mellin → Fourier: use `mellin_eq_fourier` to get `𝓕(g)(...)` form
4. Extract cosine via real-valuedness
5. Change variables and identify the carrier function

The full chain:
  riemannXi(1/2+iτ/2)
  = -(1+τ²)/16 · mellin(f_modif)(1/4+iτ/4) + 1/2     [algebraic, proven]
  = -(1+τ²)/16 · 4·∫₁^∞ 2cos(τ/4·log t)·t^{-3/4}·[θ(t)-1]/2 dt + 1/2
                                                      [FE symmetry + cosine]
  = -(1+τ²)·∑_{n≥1}∫₀^∞ cos(τv)·e^v·e^{-πn²e^{4v}} dv + 1/2
                                                      [t = e^{4v}]
  = ∫_ℝ cos(τv)·Φ(|v|) dv           [IBP: -(1+τ²)·cos = cos·(carrier)]
-/

/-- **Self-symmetry of Λ₀ for the Riemann zeta FE-pair.**

The functional equation `Λ₀(k-s) = ε·Λ₀^{symm}(s)` combined with
the self-duality of `hurwitzEvenFEPair(0)` gives `Λ₀(1/2-s) = Λ₀(s)`.

This is the "even" symmetry of the completed Riemann zeta around `s = 1/4`. -/
theorem Λ₀_self_symmetric (s : ℂ) :
    P.Λ₀ (1/2 - s) = P.Λ₀ s := by
  -- Use completedRiemannZeta₀(1-t) = completedRiemannZeta₀(t) with t = 2s
  -- completedRiemannZeta₀(t) = P.Λ₀(t/2)/2 (definitionally)
  -- So P.Λ₀((1-2s)/2)/2 = P.Λ₀(s)/2
  have h := completedRiemannZeta₀_one_sub (2 * s)
  show mellin P.f_modif (1 / 2 - s) = mellin P.f_modif s
  have hlhs : completedRiemannZeta₀ (1 - 2 * s) = mellin P.f_modif ((1 - 2 * s) / 2) / 2 := rfl
  have hrhs : completedRiemannZeta₀ (2 * s) = mellin P.f_modif (2 * s / 2) / 2 := rfl
  rw [hlhs, hrhs] at h
  have ha : (1 - 2 * s) / 2 = (1 / 2 - s : ℂ) := by ring
  have hb : 2 * s / 2 = s := by ring
  rw [ha, hb] at h
  -- h : mellin P.f_modif (1/2 - s) / 2 = mellin P.f_modif s / 2
  simpa [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_left_inj'] using h

-- ═══════════════════════════════════════════════════════════════════
-- § 8. The Mellin-to-cosine bridge
-- ═══════════════════════════════════════════════════════════════════
-- § 8. Intermediate lemmas for the Mellin-to-cosine bridge
-- ═══════════════════════════════════════════════════════════════════

/-!
### Mathematical overview of the Mellin → cosine derivation

We prove `riemannXi(1/2+iτ/2) = ∫_ℝ cos(τu) · Φ(|u|) du` where
`Φ = phi_carrier` in four steps:

**A. Mellin-cosine form** (functional equation folding + substitution `t = e^{4v}`):

  `mellin(f_modif)(1/4+iτ/4) = 16 · ∑_{n≥1} ∫₀^∞ e^v cos(τv) e^{-πn²e^{4v}} dv`

**B. IBP identity per n** (integration by parts twice on `cos''(τv) = -τ²cos(τv)`):

  `-(1+τ²) ∫₀^∞ h_n cos = (1-4πn²)e^{-πn²} + ∫₀^∞ cos · carrier_n dv`

  where `h_n(v) = e^{v-πn²e^{4v}}`, and `carrier_n` is the n-th phi_term.

**C. Theta boundary cancellation** (Jacobi theta FE at `t = 1`):

  `∑_{n≥1} (1-4πn²)e^{-πn²} = -1/2`

  Proof: θ'(1) = -θ(1)/4 from differentiating `θ(1/t) = √t·θ(t)` at t=1.
  Then ∑(1-4πn²)e^{-πn²} = (θ(1)-1)/2 - 4π·θ(1)/(8π) = (θ(1)-1)/2 - θ(1)/2 = -1/2.

**D. Assembly:**
  `ξ(1/2+iτ/2) = -(1+τ²)/16 · 16 · ∑∫h_n cos + 1/2`
  `= ∑[(1-4πn²)e^{-πn²}] + 1/2 + 8∑∫cos·carrier_n`
  `= -1/2 + 1/2 + ∫_ℝ cos(τu)·Φ(|u|) du`
  `= ∫_ℝ cos(τu)·Φ(|u|) du`

References:
* N.G. de Bruijn, Duke Math. J. 17 (1950), §2
* H.M. Edwards, "Riemann's Zeta Function" (1974), Ch. 1
-/

private def ibpKernel (n : ℕ) (v : ℝ) : ℝ :=
  Real.exp (v - Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v))

private def ibpKernel' (n : ℕ) (v : ℝ) : ℝ :=
  (1 - 4 * Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) * ibpKernel n v

private theorem ibpKernel_nonneg (n : ℕ) (v : ℝ) : 0 ≤ ibpKernel n v := by
  unfold ibpKernel
  positivity

private theorem ibpKernel_eq_prod (n : ℕ) (v : ℝ) :
    ibpKernel n v =
      Real.exp v * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) := by
  unfold ibpKernel
  rw [show v - Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v) =
      v + (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) by ring]
  rw [Real.exp_add]

private theorem ibpKernel_zero (n : ℕ) :
    ibpKernel n 0 = Real.exp (-Real.pi * (n : ℝ) ^ 2) := by
  rw [ibpKernel_eq_prod]
  simp

private theorem ibpKernel'_zero (n : ℕ) :
    ibpKernel' n 0 = (1 - 4 * Real.pi * (n : ℝ) ^ 2) * Real.exp (-Real.pi * (n : ℝ) ^ 2) := by
  unfold ibpKernel'
  rw [ibpKernel_zero]
  simp

private theorem ibpKernel_hasDerivAt (n : ℕ) (v : ℝ) :
    HasDerivAt (ibpKernel n) (ibpKernel' n v) v := by
  have h_inner : HasDerivAt
      (fun x : ℝ => x - Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * x))
      (1 - 4 * Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) v := by
    have h_exp4 : HasDerivAt (fun x : ℝ => Real.exp (4 * x)) (4 * Real.exp (4 * v)) v := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (((hasDerivAt_id v).const_mul 4).exp)
    convert (hasDerivAt_id v).sub (h_exp4.const_mul (Real.pi * (n : ℝ) ^ 2)) using 1
    ring
  change HasDerivAt
    (fun x : ℝ => Real.exp (x - Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * x)))
    (ibpKernel' n v) v
  simpa [ibpKernel, ibpKernel', mul_comm] using h_inner.exp

private theorem exp_eight_eq_sq_exp_four (v : ℝ) :
    Real.exp (8 * v) = Real.exp (4 * v) ^ 2 := by
  rw [sq, ← Real.exp_add]
  ring_nf

private theorem ibpKernel'_hasDerivAt (n : ℕ) (v : ℝ) :
    HasDerivAt
      (ibpKernel' n)
      (((1 - 24 * Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v) +
          16 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (8 * v)) * ibpKernel n v)) v := by
  have h_fac : HasDerivAt
      (fun x : ℝ => 1 - 4 * Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * x))
      (-16 * Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) v := by
    have h_exp4 : HasDerivAt (fun x : ℝ => Real.exp (4 * x)) (4 * Real.exp (4 * v)) v := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (((hasDerivAt_id v).const_mul 4).exp)
    convert (h_exp4.const_mul (4 * Real.pi * (n : ℝ) ^ 2)).neg.const_add 1 using 1
    ring
  have hraw := h_fac.mul (ibpKernel_hasDerivAt n v)
  have hsqexp : Real.exp (8 * v) = Real.exp (4 * v) ^ 2 := exp_eight_eq_sq_exp_four v
  convert hraw using 1
  rw [ibpKernel', hsqexp]
  ring_nf

private theorem ibpKernel_second_deriv_eq_self_add_phi (n : ℕ) (v : ℝ) :
    ((1 - 24 * Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v) +
        16 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (8 * v)) * ibpKernel n v) =
      ibpKernel n v + 8 * phi_term n v := by
  have hphi :
      phi_term n v =
        (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (8 * v) -
          3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) * ibpKernel n v := by
    unfold phi_term
    have h4e : Real.exp (4 * v) * Real.exp v = Real.exp (5 * v) := by
      rw [← Real.exp_add]
      ring_nf
    have h8e : Real.exp (8 * v) * Real.exp v = Real.exp (9 * v) := by
      rw [← Real.exp_add]
      ring_nf
    calc
      (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * v) -
          3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * v)) *
          Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) =
        (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * (Real.exp (8 * v) * Real.exp v) -
          3 * Real.pi * (n : ℝ) ^ 2 * (Real.exp (4 * v) * Real.exp v)) *
            Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) := by rw [h8e, h4e]
      _ = (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (8 * v) -
            3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) *
            (Real.exp v * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v))) := by ring
      _ = (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (8 * v) -
            3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) * ibpKernel n v := by
            rw [ibpKernel_eq_prod]
  rw [hphi]
  ring_nf


/-- **A. Mellin-cosine form.** The Mellin integral at the critical line equals a sum of
cosine integrals, after FE folding and the substitution `t = e^{4v}`.

  `mellin(f_modif)(1/4+iτ/4) = 16 · ∑_{n≥1} ∫₀^∞ e^v cos(τv) e^{-πn²e^{4v}} dv`

Proof sketch:
1. `f_modif(t)` on `(1,∞)` = `θ(t)-1 = 2∑_{n≥1}e^{-πn²t}`
2. `f_modif(t)` on `(0,1)` = `θ(t)-t^{-1/2}`, which by θ FE = `t^{-1/2}(θ(1/t)-1)` = `2t^{-1/2}∑e^{-πn²/t}`
3. Folding via `t → 1/t` in ∫₀¹: combines with ∫₁^∞ to give `2∫₁^∞ t^{-3/4}cos(τ/4·log t)·2∑e^{-πn²t} dt`
4. Substitution `t = e^{4v}`: gives `16∑∫₀^∞ e^v cos(τv) e^{-πn²e^{4v}} dv` -/
private theorem f_modif_eq_theta_series_of_one_lt (t : ℝ) (ht : 1 < t) :
    P.f_modif t = ↑(2 * ∑' n : ℕ, Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t)) := by
  have hsum :
      HasSum
        (fun n : ℕ => 2 * Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t))
        (cosKernel (0 : UnitAddCircle) t - 1) := by
    simpa using hasSum_nat_cosKernel₀ (a := 0) (show 0 < t by linarith)
  have htsum :
      (∑' n : ℕ, 2 * Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t)) =
        cosKernel (0 : UnitAddCircle) t - 1 := hsum.tsum_eq
  have ht_mem : t ∈ Set.Ioi (1 : ℝ) := ht
  have ht_not_mem : t ∉ Set.Ioo (0 : ℝ) 1 := by
    have hnot : ¬ t < (1 : ℝ) := not_lt.mpr (le_of_lt ht)
    intro ht'
    exact hnot ht'.2
  calc
    P.f_modif t = ↑(cosKernel (0 : UnitAddCircle) t - 1) := by
      rw [show P = hurwitzEvenFEPair (0 : UnitAddCircle) by rfl]
      rw [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem ht_mem, indicator_of_notMem ht_not_mem]
      simp [hurwitzEvenFEPair, evenKernel_zero_eq_cosKernel_zero]
    _ = ↑(∑' n : ℕ, 2 * Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t)) := by rw [← htsum]
    _ = ↑(2 * ∑' n : ℕ, Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t)) := by
      congr 1
      rw [tsum_mul_left]

private theorem f_modif_eq_theta_series_of_pos_lt_one (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    P.f_modif t =
      ↑(2 * t ^ (-(1 / 2 : ℝ)) *
        ∑' n : ℕ, Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 / t)) := by
  have hfe := P.hf_modif_FE (x := 1 / t) (one_div_pos.mpr ht0)
  have hfe' : P.f_modif t = (P.ε * ↑((1 / t) ^ P.k)) • P.g_modif (1 / t) := by
    simpa [one_div_one_div] using hfe
  have ht_inv : 1 < 1 / t := by
    simpa [one_div] using (one_lt_inv₀ ht0).2 ht1
  have hupper := f_modif_eq_theta_series_of_one_lt (1 / t) ht_inv
  have hg_eq : P.g_modif (1 / t) = P.f_modif (1 / t) := by
    rw [show P = hurwitzEvenFEPair (0 : UnitAddCircle) by rfl]
    have hmem : 1 / t ∈ Set.Ioi (1 : ℝ) := ht_inv
    have hnot : 1 / t ∉ Set.Ioo (0 : ℝ) 1 := notMem_Ioo_of_ge (le_of_lt ht_inv)
    rw [WeakFEPair.g_modif, WeakFEPair.f_modif]
    rw [Pi.add_apply, indicator_of_mem hmem, indicator_of_notMem hnot]
    rw [Pi.add_apply, indicator_of_mem hmem, indicator_of_notMem hnot]
    simp [hurwitzEvenFEPair, evenKernel_zero_eq_cosKernel_zero]
  have hrpow : (1 / t) ^ (1 / 2 : ℝ) = t ^ (-(1 / 2 : ℝ)) := by
    simpa [one_div] using (Real.rpow_neg_eq_inv_rpow t (1 / 2 : ℝ)).symm
  have htsum_eq :
      (∑' n : ℕ, Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * (1 / t))) =
        ∑' n : ℕ, Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 / t) := by
    apply tsum_congr
    intro n
    congr 1
    ring
  calc
    P.f_modif t = (P.ε * ↑((1 / t) ^ P.k)) • P.g_modif (1 / t) := hfe'
    _ = ↑((1 / t) ^ (1 / 2 : ℝ)) * P.f_modif (1 / t) := by
      rw [show P = hurwitzEvenFEPair (0 : UnitAddCircle) by rfl]
      rw [hg_eq]
      simp [hurwitzEvenFEPair, smul_eq_mul]
    _ = ↑((1 / t) ^ (1 / 2 : ℝ)) *
          ↑(2 * ∑' n : ℕ, Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * (1 / t))) := by
      rw [hupper]
    _ = ↑(((1 / t) ^ (1 / 2 : ℝ)) *
          (2 * ∑' n : ℕ, Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * (1 / t)))) := by
      simp
    _ = ↑(2 * t ^ (-(1 / 2 : ℝ)) *
          ∑' n : ℕ, Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 / t)) := by
      congr 1
      rw [hrpow, htsum_eq]
      ring

private theorem integral_comp_exp_four_Ioi {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi (1 : ℝ)))
    (hg1 : IntegrableOn g (Set.Ici (1 : ℝ)))
    (hg2 : IntegrableOn (fun v : ℝ => g (Real.exp (4 * v)) * (4 * Real.exp (4 * v)))
      (Set.Ici (0 : ℝ))) :
    (∫ v in Set.Ioi (0 : ℝ), g (Real.exp (4 * v)) * (4 * Real.exp (4 * v))) =
      ∫ t in Set.Ioi (1 : ℝ), g t := by
  have hf : ContinuousOn (fun v : ℝ => Real.exp (4 * v)) (Set.Ici (0 : ℝ)) := by
    fun_prop
  have hft : Tendsto (fun v : ℝ => Real.exp (4 * v)) atTop atTop := by
    have hmul : Tendsto (fun v : ℝ => 4 * v) atTop atTop := by
      simpa [mul_comm] using (tendsto_id.const_mul_atTop (by positivity : 0 < (4 : ℝ)))
    exact Real.tendsto_exp_atTop.comp hmul
  have hff' : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun v : ℝ => Real.exp (4 * v)) (4 * Real.exp (4 * x)) (Set.Ioi x) x := by
    intro x hx
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      ((((hasDerivAt_id x).const_mul 4).exp).hasDerivWithinAt)
  have himage_Ioi : (fun v : ℝ => Real.exp (4 * v)) '' Set.Ioi (0 : ℝ) ⊆ Set.Ioi (1 : ℝ) := by
    rintro y ⟨x, hx, rfl⟩
    have hx0 : 0 < x := hx
    simpa using (Real.exp_lt_exp.mpr (show (0 : ℝ) < 4 * x by nlinarith))
  have himage_Ici : (fun v : ℝ => Real.exp (4 * v)) '' Set.Ici (0 : ℝ) ⊆ Set.Ici (1 : ℝ) := by
    rintro y ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ x := hx
    simpa using (Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 4 * x by nlinarith))
  simpa using
    (integral_comp_mul_deriv_Ioi hf hft hff' (hg_cont.mono himage_Ioi) (hg1.mono_set himage_Ici) hg2)

private theorem g_modif_eq_f_modif (x : ℝ) :
    P.g_modif x = P.f_modif x := by
  rw [show P = hurwitzEvenFEPair (0 : UnitAddCircle) by rfl]
  by_cases h1 : x ∈ Set.Ioi (1 : ℝ)
  · have hnot : x ∉ Set.Ioo (0 : ℝ) 1 := Set.notMem_Ioo_of_ge (le_of_lt h1)
    rw [WeakFEPair.g_modif, WeakFEPair.f_modif]
    rw [Pi.add_apply, Pi.add_apply, indicator_of_mem h1, indicator_of_notMem hnot,
      indicator_of_mem h1, indicator_of_notMem hnot]
    simp [hurwitzEvenFEPair, evenKernel_zero_eq_cosKernel_zero]
  · by_cases h0 : x ∈ Set.Ioo (0 : ℝ) 1
    · rw [WeakFEPair.g_modif, WeakFEPair.f_modif]
      rw [Pi.add_apply, Pi.add_apply, indicator_of_notMem h1, indicator_of_mem h0,
        indicator_of_notMem h1, indicator_of_mem h0]
      simp [hurwitzEvenFEPair, evenKernel_zero_eq_cosKernel_zero]
    · rw [WeakFEPair.g_modif, WeakFEPair.f_modif]
      rw [Pi.add_apply, Pi.add_apply, indicator_of_notMem h1, indicator_of_notMem h0,
        indicator_of_notMem h1, indicator_of_notMem h0]

private theorem critical_weight_add_fold (t τ : ℝ) (ht : 0 < t) :
    (t : ℂ) ^ (1 / 4 + I * ↑τ / 4 - 1) + (t : ℂ) ^ (-(1 / 4 + I * ↑τ / 4) - 1 / 2) =
      ↑(2 * t ^ (-(3 / 4 : ℝ)) * Real.cos ((τ / 4) * Real.log t)) := by
  have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hlog : Complex.log (t : ℂ) = Real.log t := (Complex.ofReal_log (le_of_lt ht)).symm
  rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne, hlog]
  have h1 : (↑(Real.log t) : ℂ) * (1 / 4 + I * ↑τ / 4 - 1) =
      ↑(Real.log t * (-(3 / 4 : ℝ))) + ↑((τ / 4) * Real.log t) * I := by
    apply Complex.ext <;>
      simp [sub_eq_add_neg, add_mul, mul_add, mul_assoc, mul_comm, mul_left_comm] <;> ring
  have h2 : (↑(Real.log t) : ℂ) * (-(1 / 4 + I * ↑τ / 4) - 1 / 2) =
      ↑(Real.log t * (-(3 / 4 : ℝ))) + ↑(-((τ / 4) * Real.log t)) * I := by
    apply Complex.ext <;>
      simp [sub_eq_add_neg, add_mul, mul_add, mul_assoc, mul_comm, mul_left_comm] <;> ring
  rw [h1, h2, Complex.exp_add_mul_I, Complex.exp_add_mul_I]
  have hexp : Complex.exp (↑(Real.log t * (-(3 / 4 : ℝ))) : ℂ) = ↑(t ^ (-(3 / 4 : ℝ))) := by
    simpa [Real.rpow_def_of_pos ht] using
      (Complex.ofReal_exp (Real.log t * (-(3 / 4 : ℝ)))).symm
  rw [hexp]
  simp [Real.sin_neg, Real.cos_neg, mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm]
  ring

private theorem lower_branch_fold (τ : ℝ) :
    ∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (1 / 4 + I * ↑τ / 4 - 1) * P.f_modif t =
      ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-(1 / 4 + I * ↑τ / 4) - 1 / 2) * P.f_modif t := by
  let s : ℂ := 1 / 4 + I * ↑τ / 4
  let g : ℝ → ℂ := Set.indicator (Set.Ioi (1 : ℝ))
    (fun x : ℝ => (x : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) * P.f_modif x)
  have hmain :
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * g t⁻¹ =
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (-s - 1) * g t := by
    simpa [mellin, smul_eq_mul, sub_eq_add_neg] using mellin_comp_inv g s
  have hleft :
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * g t⁻¹ =
        ∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (s - 1) * P.f_modif t := by
    calc
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * g t⁻¹
          = ∫ t in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioo (0 : ℝ) 1)
              (fun t : ℝ => (t : ℂ) ^ (s - 1) * P.f_modif t) t := by
              refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
              intro t ht
              have ht0 : 0 < t := ht
              have hmem : t⁻¹ ∈ Set.Ioi (1 : ℝ) ↔ t < 1 := by
                rw [Set.mem_Ioi]
                simpa [ht0] using (one_lt_inv_iff₀ : 1 < t⁻¹ ↔ 0 < t ∧ t < 1)
              by_cases hlt : t < 1
              · have hfe0 := P.hf_modif_FE (x := t) ht0
                rw [g_modif_eq_f_modif t] at hfe0
                have hfe : P.f_modif t⁻¹ = ↑(t ^ (1 / 2 : ℝ)) * P.f_modif t := by
                  rw [show P = hurwitzEvenFEPair (0 : UnitAddCircle) by rfl] at hfe0 ⊢
                  simpa [one_div, smul_eq_mul, hurwitzEvenFEPair] using hfe0
                have hpow_inv : (((↑t : ℂ)⁻¹) ^ (((1 / 2 : ℝ) : ℂ))) =
                    ↑((t⁻¹ : ℝ) ^ (1 / 2 : ℝ)) := by
                  simpa [Complex.ofReal_inv] using
                    (Complex.ofReal_cpow (inv_nonneg.2 ht0.le) (1 / 2 : ℝ)).symm
                have hhalf_real : (t⁻¹ : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = 1 := by
                  rw [inv_rpow ht0.le]
                  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos ht0 _).ne'
                have hhalf : (((↑t : ℂ)⁻¹) ^ (((1 / 2 : ℝ) : ℂ))) * ↑(t ^ (1 / 2 : ℝ)) = 1 := by
                  rw [hpow_inv]
                  rw [← Complex.ofReal_mul, hhalf_real]
                  simp
                have hhalf' :
                    (((↑t : ℂ)⁻¹) ^ (((1 / 2 : ℝ) : ℂ))) *
                        (↑(t ^ (1 / 2 : ℝ)) * P.f_modif t) = P.f_modif t := by
                  calc
                    (((↑t : ℂ)⁻¹) ^ (((1 / 2 : ℝ) : ℂ))) *
                        (↑(t ^ (1 / 2 : ℝ)) * P.f_modif t)
                        = ((((↑t : ℂ)⁻¹) ^ (((1 / 2 : ℝ) : ℂ))) * ↑(t ^ (1 / 2 : ℝ))) *
                            P.f_modif t := by ring
                    _ = P.f_modif t := by rw [hhalf, one_mul]
                have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := by
                  exact ⟨ht0, hlt⟩
                dsimp [g]
                rw [Set.indicator_of_mem (hmem.mpr hlt), Set.indicator_of_mem ht_mem]
                rw [hfe]
                congr 1
                simpa [Complex.ofReal_inv] using hhalf'
              · have hnot : t⁻¹ ∉ Set.Ioi (1 : ℝ) := by rwa [hmem]
                have hnot' : t ∉ Set.Ioo (0 : ℝ) 1 := fun hm => hlt hm.2
                simp [g, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot']
      _ = ∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (s - 1) * P.f_modif t := by
            rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo,
              inter_eq_right.mpr Ioo_subset_Ioi_self]
  have hright :
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (-s - 1) * g t =
        ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1 / 2) * P.f_modif t := by
    calc
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (-s - 1) * g t
          = ∫ t in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioi (1 : ℝ))
              (fun t : ℝ => (t : ℂ) ^ (-s - 1 / 2) * P.f_modif t) t := by
              refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
              intro t ht
              by_cases h1 : t ∈ Set.Ioi (1 : ℝ)
              · have ht1 : 0 < t := lt_trans zero_lt_one h1
                simp [g, Set.indicator_of_mem h1]
                rw [← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht1.ne')]
                congr 1
                ring_nf
              · simp [g, Set.indicator_of_notMem h1]
      _ = ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1 / 2) * P.f_modif t := by
            rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi,
              inter_eq_right.mpr (by intro t ht; simpa using (lt_trans zero_lt_one ht))]
  calc
    ∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (1 / 4 + I * ↑τ / 4 - 1) * P.f_modif t
        = ∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (s - 1) * P.f_modif t := by
            simpa [s] using (MeasureTheory.integral_Ioc_eq_integral_Ioo
              (f := fun t : ℝ => (t : ℂ) ^ (s - 1) * P.f_modif t) (x := (0 : ℝ)) (y := (1 : ℝ)))
    _ = ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * g t⁻¹ := hleft.symm
    _ = ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (-s - 1) * g t := hmain
    _ = ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-(1 / 4 + I * ↑τ / 4) - 1 / 2) * P.f_modif t := by
          simpa [s, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hright

private theorem integral_two_exp_neg_mul_Ioi_one (a : ℝ) (ha : 0 < a) :
    ∫ t in Set.Ioi (1 : ℝ), 2 * Real.exp (-(a * t)) = 2 * Real.exp (-a) / a := by
  calc
    ∫ t in Set.Ioi (1 : ℝ), 2 * Real.exp (-(a * t)) =
        a⁻¹ • ∫ x in Set.Ioi a, 2 * Real.exp (-x) := by
          simpa [Function.comp, mul_assoc, mul_comm, mul_left_comm] using
            (MeasureTheory.integral_comp_mul_left_Ioi (g := fun x : ℝ => 2 * Real.exp (-x)) 1 ha)
    _ = a⁻¹ * (2 * ∫ x in Set.Ioi a, Real.exp (-x)) := by
          rw [smul_eq_mul, integral_const_mul]
    _ = a⁻¹ * (2 * Real.exp (-a)) := by
          rw [integral_exp_neg_Ioi]
    _ = 2 * Real.exp (-a) / a := by
          field_simp [ha.ne']

private theorem summable_integral_two_exp_neg_sq_mul_Ioi_one :
    Summable (fun n : ℕ =>
      ∫ t in Set.Ioi (1 : ℝ), 2 * Real.exp (-(Real.pi * (↑(n + 1) : ℝ) ^ 2 * t))) := by
  refine Summable.of_nonneg_of_le
      (f := fun n : ℕ => 2 * Real.exp (-Real.pi * (↑(n + 1) : ℝ)))
      (fun n => by
    rw [integral_two_exp_neg_mul_Ioi_one _]
    · exact le_of_lt (by positivity)
    · positivity) (fun n => ?_) ?_
  · rw [integral_two_exp_neg_mul_Ioi_one _]
    · let a : ℝ := Real.pi * (↑(n + 1) : ℝ) ^ 2
      have ha_pos : 0 < a := by
        dsimp [a]
        positivity
      have ha_ge_one : 1 ≤ a := by
        have hsq : (1 : ℝ) ≤ (↑(n + 1) : ℝ) ^ 2 := by
          have h1_nat : (1 : ℕ) ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
          have h1 : (1 : ℝ) ≤ (↑(n + 1) : ℝ) := by exact_mod_cast h1_nat
          nlinarith
        dsimp [a]
        nlinarith [Real.pi_gt_three, hsq]
      have hdiv : 2 * Real.exp (-a) / a ≤ 2 * Real.exp (-a) := by
        have h_inv : a⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ ha_ge_one
        have h_nonneg : 0 ≤ 2 * Real.exp (-a) := by positivity
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h_inv h_nonneg
      have hsq' : (↑(n + 1) : ℝ) ≤ (↑(n + 1) : ℝ) ^ 2 := by
        have h1_nat : (1 : ℕ) ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
        have h1 : (1 : ℝ) ≤ (↑(n + 1) : ℝ) := by exact_mod_cast h1_nat
        nlinarith
      have hpi_le : Real.pi * (↑(n + 1) : ℝ) ≤ a := by
        dsimp [a]
        nlinarith [Real.pi_pos, hsq']
      have hexp : 2 * Real.exp (-a) ≤ 2 * Real.exp (-Real.pi * (↑(n + 1) : ℝ)) := by
        have hmono : Real.exp (-a) ≤ Real.exp (-Real.pi * (↑(n + 1) : ℝ)) := by
          apply Real.exp_monotone
          nlinarith
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
      exact hdiv.trans hexp
    · show 0 < Real.pi * (↑(n + 1) : ℝ) ^ 2
      positivity
  · have hsumexp : Summable (fun n : ℕ => 2 * Real.exp (-Real.pi * (↑(n + 1) : ℝ))) := by
      have hbase : Summable (fun n : ℕ => Real.exp ((-Real.pi) * (↑(n + 1) : ℝ))) :=
        Real.summable_exp_nat_mul_of_ge (c := -Real.pi) (by linarith [Real.pi_pos])
          (f := fun n : ℕ => (↑(n + 1) : ℝ)) (fun i => by
            have hi : (i : ℝ) ≤ (↑(i + 1) : ℝ) := by exact_mod_cast Nat.le_succ i
            simpa using hi)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hbase.mul_left 2
    simpa using hsumexp

private def upperTerm (τ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  4 * t ^ (-(3 / 4 : ℝ)) * Real.cos ((τ / 4) * Real.log t) *
    Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t)

private theorem upperTerm_integrable (τ : ℝ) (n : ℕ) :
    IntegrableOn (upperTerm τ n) (Set.Ioi (1 : ℝ)) := by
  let a : ℝ := Real.pi * (↑(n + 1) : ℝ) ^ 2
  have ha : 0 < a := by
    dsimp [a]
    positivity
  change Integrable (upperTerm τ n) (volume.restrict (Set.Ioi (1 : ℝ)))
  have hExp : Integrable (fun t : ℝ => Real.exp (-(a * t))) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    simpa [IntegrableOn, a] using (exp_neg_integrableOn_Ioi 1 ha)
  have hPowMeas : AEStronglyMeasurable (fun t : ℝ => t ^ (-(3 / 4 : ℝ)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable
      (continuousOn_of_forall_continuousAt fun t ht => ?_) measurableSet_Ioi
    exact Real.continuousAt_rpow_const t (-(3 / 4 : ℝ))
      (Or.inl (ne_of_gt (lt_trans zero_lt_one ht)))
  have hPowBound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))), ‖t ^ (-(3 / 4 : ℝ))‖ ≤ 1 := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ t from (lt_trans zero_lt_one ht).le) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt ht) (by norm_num)
  have hExpPow : Integrable (fun t : ℝ => Real.exp (-(a * t)) * t ^ (-(3 / 4 : ℝ)))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    hExp.mul_bdd hPowMeas hPowBound
  have hCosMeas : AEStronglyMeasurable (fun t : ℝ => Real.cos ((τ / 4) * Real.log t))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable
      (continuousOn_of_forall_continuousAt fun t ht => ?_) measurableSet_Ioi
    exact (Real.continuous_cos.continuousAt).comp <|
      (Real.continuousAt_log (ne_of_gt (lt_trans zero_lt_one ht))).const_mul (τ / 4)
  have hCosBound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ‖Real.cos ((τ / 4) * Real.log t)‖ ≤ 1 := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    simpa using abs_cos_le_one ((τ / 4) * Real.log t)
  have hAll : Integrable (fun t : ℝ =>
      (Real.exp (-(a * t)) * t ^ (-(3 / 4 : ℝ))) * Real.cos ((τ / 4) * Real.log t))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    hExpPow.mul_bdd hCosMeas hCosBound
  refine (hAll.const_mul 4).congr ?_
  filter_upwards with t
  simp [upperTerm, a]
  ring

private theorem upperTerm_transformed_integrable (τ : ℝ) (n : ℕ) :
    IntegrableOn
      (fun v : ℝ => upperTerm τ n (Real.exp (4 * v)) * (4 * Real.exp (4 * v)))
      (Set.Ioi (0 : ℝ)) := by
  let a : ℝ := Real.pi * (↑(n + 1) : ℝ) ^ 2
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hrate : 0 < 4 * a - 1 := by
    have hage : 1 ≤ a := by
      dsimp [a]
      have hsq : (1 : ℝ) ≤ (↑(n + 1) : ℝ) ^ 2 := by
        have h1_nat : (1 : ℕ) ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
        have h1 : (1 : ℝ) ≤ (↑(n + 1) : ℝ) := by exact_mod_cast h1_nat
        nlinarith
      nlinarith [Real.pi_gt_three, hsq]
    nlinarith
  change Integrable
      (fun v : ℝ => upperTerm τ n (Real.exp (4 * v)) * (4 * Real.exp (4 * v)))
      (volume.restrict (Set.Ioi (0 : ℝ)))
  let G : ℝ → ℝ := fun v =>
    16 * Real.exp v * Real.cos (τ * v) * Real.exp (-(a * Real.exp (4 * v)))
  have hExp : Integrable (fun v : ℝ => Real.exp (-((4 * a - 1) * v)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    change IntegrableOn (fun v : ℝ => Real.exp (-((4 * a - 1) * v))) (Set.Ioi (0 : ℝ)) volume
    convert (exp_neg_integrableOn_Ioi 0 hrate) using 1
    ext v
    congr 1
    ring
  have hGCont : Continuous G := by
    have h1 : Continuous fun v : ℝ => Real.exp v := Real.continuous_exp
    have h2 : Continuous fun v : ℝ => Real.cos (τ * v) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have h3 : Continuous fun v : ℝ => Real.exp (-(a * Real.exp (4 * v))) := by
      refine Real.continuous_exp.comp ?_
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul a).neg
    simpa [G, mul_assoc, mul_left_comm, mul_comm] using ((h1.mul h2).mul h3).const_mul 16
  have hGMeas : AEStronglyMeasurable G (volume.restrict (Set.Ioi (0 : ℝ))) := by
    exact hGCont.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hGBound : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖G v‖ ≤ 16 * Real.exp (-((4 * a - 1) * v)) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    have hexp4_ge : 4 * v ≤ Real.exp (4 * v) := by
      have haux := Real.add_one_le_exp (4 * v)
      nlinarith
    have hexp_le : Real.exp v * Real.exp (-(a * Real.exp (4 * v))) ≤
        Real.exp (-((4 * a - 1) * v)) := by
      rw [show Real.exp v * Real.exp (-(a * Real.exp (4 * v))) =
          Real.exp (v - a * Real.exp (4 * v)) by rw [← Real.exp_add]; ring_nf]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      ‖G v‖ = |16 * Real.exp v * Real.cos (τ * v) * Real.exp (-(a * Real.exp (4 * v)))| := by
        simp [G]
      _ = 16 * Real.exp v * |Real.cos (τ * v)| * Real.exp (-(a * Real.exp (4 * v))) := by
        have hExpv : 0 ≤ Real.exp v := by positivity
        have hExp4 : 0 ≤ Real.exp (-(a * Real.exp (4 * v))) := by positivity
        rw [abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (show 0 ≤ (16 : ℝ) by positivity),
          abs_of_nonneg hExpv, abs_of_nonneg hExp4]
      _ ≤ 16 * Real.exp v * 1 * Real.exp (-(a * Real.exp (4 * v))) := by
        gcongr
        exact abs_cos_le_one (τ * v)
      _ = 16 * (Real.exp v * Real.exp (-(a * Real.exp (4 * v)))) := by ring
      _ ≤ 16 * Real.exp (-((4 * a - 1) * v)) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ (16 : ℝ) by positivity)
  have hG : Integrable G (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (hExp.const_mul 16).mono' hGMeas hGBound
  refine hG.congr ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
  filter_upwards with v hv
  have hpow : Real.exp (4 * v) ^ (-(3 / 4 : ℝ)) = Real.exp (-3 * v) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos (4 * v)), Real.log_exp]
    ring_nf
  have hcos : Real.cos ((τ / 4) * Real.log (Real.exp (4 * v))) = Real.cos (τ * v) := by
    rw [Real.log_exp]
    congr 1
    ring
  have hmul : Real.exp (-3 * v) * Real.exp (4 * v) = Real.exp v := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    G v = 16 * Real.exp v * Real.cos (τ * v) * Real.exp (-(a * Real.exp (4 * v))) := by
      simp [G]
    _ = 16 * (Real.exp (-3 * v) * Real.exp (4 * v)) * Real.cos (τ * v) *
        Real.exp (-(a * Real.exp (4 * v))) := by
        rw [hmul]
    _ = 4 * Real.exp (-3 * v) * Real.cos (τ * v) *
        Real.exp (-(a * Real.exp (4 * v))) * (4 * Real.exp (4 * v)) := by
        ring
    _ = upperTerm τ n (Real.exp (4 * v)) * (4 * Real.exp (4 * v)) := by
      unfold upperTerm
      rw [hpow, hcos]
      simpa [a, mul_assoc, mul_left_comm, mul_comm]

private theorem upperTerm_substitution (τ : ℝ) (n : ℕ) :
    ∫ t in Set.Ioi (1 : ℝ), upperTerm τ n t =
      16 * ∫ v in Set.Ioi (0 : ℝ),
        Real.exp v * Real.cos (τ * v) *
          Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * Real.exp (4 * v)) := by
  let a : ℝ := Real.pi * (↑(n + 1) : ℝ) ^ 2
  have hcont : ContinuousOn (upperTerm τ n) (Set.Ioi (1 : ℝ)) := by
    refine (continuousOn_const.mul ?_).mul ?_ |>.mul ?_
    · refine (continuousOn_of_forall_continuousAt fun t ht => ?_)
      exact Real.continuousAt_rpow_const t (-(3 / 4 : ℝ))
        (Or.inl (ne_of_gt (lt_trans zero_lt_one ht)))
    · refine continuousOn_of_forall_continuousAt fun t ht => ?_
      exact (Real.continuous_cos.continuousAt).comp <|
        (Real.continuousAt_log (ne_of_gt (lt_trans zero_lt_one ht))).const_mul (τ / 4)
    · exact (continuousOn_of_forall_continuousAt fun t ht =>
        by
          simpa [a, mul_assoc, mul_left_comm, mul_comm] using
            ((Real.continuous_exp.continuousAt).comp
              (((continuousAt_const.mul continuousAt_id) : ContinuousAt (fun x : ℝ => a * x) t).neg)))
  have hIci : IntegrableOn (upperTerm τ n) (Set.Ici (1 : ℝ)) := by
    simpa using (integrableOn_Ici_iff_integrableOn_Ioi (f := upperTerm τ n) (b := (1 : ℝ))).2
      (upperTerm_integrable τ n)
  have hTransIci : IntegrableOn
      (fun v : ℝ => upperTerm τ n (Real.exp (4 * v)) * (4 * Real.exp (4 * v)))
      (Set.Ici (0 : ℝ)) := by
    simpa using (integrableOn_Ici_iff_integrableOn_Ioi
      (f := fun v : ℝ => upperTerm τ n (Real.exp (4 * v)) * (4 * Real.exp (4 * v)))
      (b := (0 : ℝ))).2 (upperTerm_transformed_integrable τ n)
  calc
    ∫ t in Set.Ioi (1 : ℝ), upperTerm τ n t =
        ∫ v in Set.Ioi (0 : ℝ), upperTerm τ n (Real.exp (4 * v)) * (4 * Real.exp (4 * v)) := by
          symm
          exact integral_comp_exp_four_Ioi hcont hIci hTransIci
    _ = ∫ v in Set.Ioi (0 : ℝ),
          16 * (Real.exp v * Real.cos (τ * v) * Real.exp (-(a * Real.exp (4 * v)))) := by
          refine setIntegral_congr_fun measurableSet_Ioi ?_
          intro v hv
          have hpow : Real.exp (4 * v) ^ (-(3 / 4 : ℝ)) = Real.exp (-3 * v) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos (4 * v)), Real.log_exp]
            ring_nf
          have hcos : Real.cos ((τ / 4) * Real.log (Real.exp (4 * v))) = Real.cos (τ * v) := by
            rw [Real.log_exp]
            congr 1
            ring
          have hmul : Real.exp (-3 * v) * Real.exp (4 * v) = Real.exp v := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc
            upperTerm τ n (Real.exp (4 * v)) * (4 * Real.exp (4 * v))
                = 4 * Real.exp (-3 * v) * Real.cos (τ * v) *
                    Real.exp (-(a * Real.exp (4 * v))) * (4 * Real.exp (4 * v)) := by
              unfold upperTerm
              rw [hpow, hcos]
              simpa [a, mul_assoc, mul_left_comm, mul_comm]
            _ = 16 * (Real.exp (-3 * v) * Real.exp (4 * v)) * Real.cos (τ * v) *
                  Real.exp (-(a * Real.exp (4 * v))) := by
                    ring
            _ = 16 * Real.exp v * Real.cos (τ * v) * Real.exp (-(a * Real.exp (4 * v))) := by
                    rw [hmul]
            _ = 16 * (Real.exp v * Real.cos (τ * v) * Real.exp (-(a * Real.exp (4 * v)))) := by
              ring

    _ = 16 * ∫ v in Set.Ioi (0 : ℝ),
          Real.exp v * Real.cos (τ * v) * Real.exp (-(a * Real.exp (4 * v))) := by
          rw [integral_const_mul]
    _ = 16 * ∫ v in Set.Ioi (0 : ℝ),
        Real.exp v * Real.cos (τ * v) *
          Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * Real.exp (4 * v)) := by
            simp [a]

private theorem critical_integrand_eq_tsum_upperTerm (τ t : ℝ) (ht : 1 < t) :
    (((t : ℂ) ^ (1 / 4 + I * ↑τ / 4 - 1) + (t : ℂ) ^ (-(1 / 4 + I * ↑τ / 4) - 1 / 2)) *
      P.f_modif t) =
      ∑' n : ℕ, ((upperTerm τ n t : ℝ) : ℂ) := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hweight := critical_weight_add_fold t τ ht0
  have hupper := f_modif_eq_theta_series_of_one_lt t ht
  have hsum : HasSum
      (fun n : ℕ => 2 * Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t))
      (cosKernel (0 : UnitAddCircle) t - 1) := by
    simpa using hasSum_nat_cosKernel₀ (a := 0) ht0
  calc
    (((t : ℂ) ^ (1 / 4 + I * ↑τ / 4 - 1) + (t : ℂ) ^ (-(1 / 4 + I * ↑τ / 4) - 1 / 2)) *
        P.f_modif t) =
        ↑(2 * t ^ (-(3 / 4 : ℝ)) * Real.cos ((τ / 4) * Real.log t)) *
          ↑(2 * ∑' n : ℕ, Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t)) := by
            rw [hweight, hupper]
    _ = ↑((2 * t ^ (-(3 / 4 : ℝ)) * Real.cos ((τ / 4) * Real.log t)) *
          (∑' n : ℕ, 2 * Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t))) := by
            have hsumexp :
                2 * ∑' n : ℕ, Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t) =
                  ∑' n : ℕ, 2 * Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t) := by
              rw [tsum_mul_left]
            rw [hsumexp, ← Complex.ofReal_mul]
    _ = ↑(∑' n : ℕ,
          (2 * t ^ (-(3 / 4 : ℝ)) * Real.cos ((τ / 4) * Real.log t)) *
            (2 * Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t))) := by
            congr 1
            exact (hsum.summable.tsum_mul_left _).symm
    _ = ∑' n : ℕ, ((upperTerm τ n t : ℝ) : ℂ) := by
            rw [Complex.ofReal_tsum]
            apply tsum_congr
            intro n
            simp [upperTerm]
            ring

private theorem summable_upperTerm_integral_norm (τ : ℝ) :
    Summable (fun n : ℕ => ∫ t in Set.Ioi (1 : ℝ), ‖(((upperTerm τ n t : ℝ) : ℂ))‖) := by
  refine Summable.of_nonneg_of_le
    (f := fun n : ℕ => ∫ t in Set.Ioi (1 : ℝ), 4 * Real.exp (-(Real.pi * (↑(n + 1) : ℝ) ^ 2 * t)))
    (fun n => by
      refine integral_nonneg ?_
      intro t
      positivity)
    (fun n => ?_)
    ?_
  · have hCmpInt : IntegrableOn (fun t : ℝ => 4 * Real.exp (-(Real.pi * (↑(n + 1) : ℝ) ^ 2 * t)))
        (Set.Ioi (1 : ℝ)) := by
      have hpos : 0 < Real.pi * (↑(n + 1) : ℝ) ^ 2 := by positivity
      simpa [mul_assoc] using (exp_neg_integrableOn_Ioi 1 hpos).const_mul 4
    have hTermIntC : IntegrableOn (fun t : ℝ => (((upperTerm τ n t : ℝ) : ℂ))) (Set.Ioi (1 : ℝ)) := by
      simpa using (upperTerm_integrable τ n).ofReal
    have hmono := setIntegral_mono_on hTermIntC.norm hCmpInt measurableSet_Ioi (fun t ht => by
      rw [Complex.norm_real, upperTerm]
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hpow_le : t ^ (-(3 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt ht) (by norm_num)
      have hcos : |Real.cos ((τ / 4) * Real.log t)| ≤ 1 := abs_cos_le_one _
      have hpow_nonneg : 0 ≤ t ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_nonneg (le_of_lt ht0) _
      have hexp_nonneg : 0 ≤ Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t) := by positivity
      calc
        |4 * t ^ (-(3 / 4 : ℝ)) * Real.cos ((τ / 4) * Real.log t) *
            Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t)|
          = 4 * t ^ (-(3 / 4 : ℝ)) * |Real.cos ((τ / 4) * Real.log t)| *
              Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t) := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (4 : ℝ) by positivity),
                  abs_of_nonneg hpow_nonneg, abs_of_nonneg hexp_nonneg]
        _ ≤ 4 * t ^ (-(3 / 4 : ℝ)) * 1 * Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t) := by
              gcongr
          _ ≤ 4 * Real.exp (-(Real.pi * (↑(n + 1) : ℝ) ^ 2 * t)) := by
                have hcoeff : 4 * t ^ (-(3 / 4 : ℝ)) * 1 ≤ 4 := by
                  nlinarith
                have hmul := mul_le_mul_of_nonneg_right hcoeff hexp_nonneg
                have hexpeq :
                    Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t) =
                      Real.exp (-(Real.pi * (↑(n + 1) : ℝ) ^ 2 * t)) := by
                  ring_nf
                simpa [mul_assoc, mul_left_comm, mul_comm, hexpeq] using hmul
      )
    simpa using hmono
  · have hsum := summable_integral_two_exp_neg_sq_mul_Ioi_one.mul_left 2
    convert hsum using 1
    ext n
    rw [show (fun t : ℝ => 4 * Real.exp (-(Real.pi * (↑(n + 1) : ℝ) ^ 2 * t))) =
        fun t : ℝ => 2 * (2 * Real.exp (-(Real.pi * (↑(n + 1) : ℝ) ^ 2 * t))) by
          ext t
          ring,
      integral_const_mul]

/-! ## 8a. Folding the Mellin integral onto the positive half-line -/

set_option maxHeartbeats 4000000 in
theorem mellin_cosine_form (τ : ℝ) :
    mellin P.f_modif (1/4 + I * ↑τ / 4) =
    ↑(16 * ∑' (n : ℕ), ∫ v in Set.Ioi (0 : ℝ),
        Real.exp v * Real.cos (τ * v) * Real.exp (-Real.pi * (↑(n+1))^2 * Real.exp (4*v))) := by
  let s : ℂ := 1 / 4 + I * ↑τ / 4
  have hs_int : MellinConvergent P.f_modif s := (P.toStrongFEPair.hasMellin s).1
  have hsplit_raw := MeasureTheory.integral_inter_add_diff
    (f := fun t : ℝ => (t : ℂ) ^ (s - 1) * P.f_modif t)
    (s := Set.Ioi (0 : ℝ)) (t := Set.Ioi (1 : ℝ)) measurableSet_Ioi hs_int
  have hdiff : Set.Ioi (0 : ℝ) \ Set.Ioi (1 : ℝ) = Set.Ioc (0 : ℝ) 1 := by
    ext x
    simp [Set.mem_Ioi, Set.mem_Ioc, not_lt]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioi (1 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext x
    simp [Set.mem_Ioi, and_left_comm, and_assoc]
  have hsplit :
      (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * P.f_modif t ∂volume) +
        (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 1) * P.f_modif t ∂volume) =
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * P.f_modif t ∂volume := by
    simpa [hdiff, hinter] using hsplit_raw
  have hUpperInt : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * P.f_modif t) (Set.Ioi (1 : ℝ)) := by
    simpa [MellinConvergent, smul_eq_mul] using hs_int.mono_set (by
      intro t ht
      exact lt_trans zero_lt_one (show 1 < t from ht))
  have hLowerInt : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1 / 2) * P.f_modif t) (Set.Ioi (1 : ℝ)) := by
    change Integrable (fun t : ℝ => (t : ℂ) ^ (-s - 1 / 2) * P.f_modif t)
      (volume.restrict (Set.Ioi (1 : ℝ)))
    have hMulMeas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-I * ↑τ / 2))
        (volume.restrict (Set.Ioi (1 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable
        (continuousOn_of_forall_continuousAt fun t ht => ?_) measurableSet_Ioi
      exact Complex.continuousAt_ofReal_cpow_const t (-I * ↑τ / 2)
        (Or.inr (ne_of_gt (lt_trans zero_lt_one ht)))
    have hMulBound : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioi (1 : ℝ))), ‖(t : ℂ) ^ (-I * ↑τ / 2)‖ ≤ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp
    have hMul : Integrable (fun t : ℝ => ((t : ℂ) ^ (s - 1) * P.f_modif t) * ((t : ℂ) ^ (-I * ↑τ / 2)))
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      hUpperInt.mul_bdd hMulMeas hMulBound
    refine hMul.congr ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
    filter_upwards with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    calc
      (t : ℂ) ^ (s - 1) * P.f_modif t * (t : ℂ) ^ (-I * ↑τ / 2)
          = (t : ℂ) ^ (s - 1) * (t : ℂ) ^ (-I * ↑τ / 2) * P.f_modif t := by ring
      _ = (t : ℂ) ^ ((s - 1) + (-I * ↑τ / 2)) * P.f_modif t := by
            rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
      _ = (t : ℂ) ^ (-s - 1 / 2) * P.f_modif t := by
          congr 1
          simp [s]
          ring_nf
  have hAdd :
      mellin P.f_modif s =
        ∫ t in Set.Ioi (1 : ℝ),
          (((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (-s - 1 / 2)) * P.f_modif t) := by
    calc
      mellin P.f_modif s =
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * P.f_modif t := by
              simp [mellin, smul_eq_mul]
      _ = (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * P.f_modif t) +
        (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 1) * P.f_modif t) := by
              exact hsplit.symm
      _ = (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * P.f_modif t) +
        (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1 / 2) * P.f_modif t) := by
              rw [lower_branch_fold]
      _ = ∫ t in Set.Ioi (1 : ℝ),
            ((t : ℂ) ^ (s - 1) * P.f_modif t + (t : ℂ) ^ (-s - 1 / 2) * P.f_modif t) := by
                exact (integral_add hUpperInt hLowerInt).symm
      _ = ∫ t in Set.Ioi (1 : ℝ),
            (((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (-s - 1 / 2)) * P.f_modif t) := by
              refine setIntegral_congr_fun measurableSet_Ioi ?_
              intro t ht
              ring
  have hTsumInt := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioi (1 : ℝ)))
    (F := fun n t => (((upperTerm τ n t : ℝ) : ℂ)))
    (fun n => (upperTerm_integrable τ n).ofReal)
    (summable_upperTerm_integral_norm τ)
  calc
    mellin P.f_modif (1 / 4 + I * ↑τ / 4)
        = ∫ t in Set.Ioi (1 : ℝ),
            (((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (-s - 1 / 2)) * P.f_modif t) := by
              simpa [s] using hAdd
    _ = ∫ t in Set.Ioi (1 : ℝ), ∑' n : ℕ, (((upperTerm τ n t : ℝ) : ℂ)) := by
          refine setIntegral_congr_fun measurableSet_Ioi ?_
          intro t ht
          simpa [s] using critical_integrand_eq_tsum_upperTerm τ t ht
    _ = ∑' n : ℕ, ∫ t in Set.Ioi (1 : ℝ), (((upperTerm τ n t : ℝ) : ℂ)) := by
          simpa [IntegrableOn] using hTsumInt.symm
    _ = ∑' n : ℕ,
          ↑(16 * ∫ v in Set.Ioi (0 : ℝ),
            Real.exp v * Real.cos (τ * v) *
              Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * Real.exp (4 * v))) := by
                apply tsum_congr
                intro n
                have hsub := congrArg Complex.ofReal (upperTerm_substitution τ n)
                simpa [integral_complex_ofReal] using hsub
    _ = ↑(∑' n : ℕ,
          16 * ∫ v in Set.Ioi (0 : ℝ),
            Real.exp v * Real.cos (τ * v) *
              Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * Real.exp (4 * v))) := by
                rw [← Complex.ofReal_tsum]
    _ = ↑(16 * ∑' n : ℕ, ∫ v in Set.Ioi (0 : ℝ),
          Real.exp v * Real.cos (τ * v) *
            Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * Real.exp (4 * v))) := by
              congr 1
              rw [tsum_mul_left]

/-! ## 8b. Integration by parts on each summand -/

/-- **B. IBP identity per n.** Integration by parts twice converts the
`-(1+τ²)` factor into the carrier polynomial plus a boundary term.

For each `n ≥ 1`, define `h_n(v) = exp(v - πn²e^{4v})`. Then:

  `-(1+τ²) ∫₀^∞ h_n(v) cos(τv) dv = (1-4πn²)e^{-πn²} + ∫₀^∞ cos(τv) · carrier_n(v) dv`

where `carrier_n(v) = (16π²n⁴e^{8v} - 24πn²e^{4v}) · e^{v-πn²e^{4v}}`
                    = `8 · phi_term n v`. -/
theorem ibp_carrier_identity (n : ℕ) (hn : 1 ≤ n) (τ : ℝ) :
    -(1 + τ^2) * ∫ v in Set.Ioi (0 : ℝ),
        Real.exp v * Real.cos (τ * v) * Real.exp (-Real.pi * (↑n)^2 * Real.exp (4*v)) =
    (1 - 4 * Real.pi * (↑n)^2) * Real.exp (-Real.pi * (↑n)^2) +
    8 * ∫ v in Set.Ioi (0 : ℝ),
        Real.cos (τ * v) * phi_term n v := by
  let g : ℝ → ℝ := fun v =>
    ibpKernel' n v * Real.cos (τ * v) + τ * ibpKernel n v * Real.sin (τ * v)
  have exp_linear_superexp_gaussian_bound : ∀ {c v : ℝ}, 0 ≤ c → c ≤ 9 → 0 ≤ v →
      Real.exp (c * v - Real.pi * Real.exp (4 * v)) ≤
        Real.exp (c / 4) * Real.exp (-(1 : ℝ) * v ^ 2) := by
    intro c v hc_nonneg hc_le hv
    rw [show Real.exp (c / 4) * Real.exp (-(1 : ℝ) * v ^ 2) =
        Real.exp (c / 4 + (-(1 : ℝ) * v ^ 2)) by rw [Real.exp_add]]
    apply Real.exp_le_exp.mpr
    have h_taylor : 8 * v ^ 2 ≤ Real.exp (4 * v) := by
      have h4v_nonneg : (0 : ℝ) ≤ 4 * v := by positivity
      have h2 := @Real.pow_div_factorial_le_exp (4 * v) h4v_nonneg 2
      simp only [Nat.factorial] at h2
      nlinarith
    have h_pi_exp : 8 * Real.pi * v ^ 2 ≤ Real.pi * Real.exp (4 * v) := by
      nlinarith [Real.pi_pos, h_taylor]
    have h_lin : c * v ≤ c * v ^ 2 + c / 4 := by
      nlinarith [sq_nonneg (v - 1 / 2)]
    have hpi : (10 : ℝ) < 8 * Real.pi := by
      nlinarith [Real.pi_gt_three]
    nlinarith [h_lin, h_pi_exp, hc_nonneg, hc_le, sq_nonneg v]
  have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hn_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have ibpKernel_bound (v : ℝ) (hv : 0 ≤ v) :
      ibpKernel n v ≤ Real.exp (1 / 4) * Real.exp (-(1 : ℝ) * v ^ 2) := by
    have hmul : Real.exp (4 * v) ≤ (n : ℝ) ^ 2 * Real.exp (4 * v) := by
      simpa using mul_le_mul_of_nonneg_right hn_sq (le_of_lt (Real.exp_pos (4 * v)))
    have hpi : Real.pi * Real.exp (4 * v) ≤ Real.pi * ((n : ℝ) ^ 2 * Real.exp (4 * v)) := by
      exact mul_le_mul_of_nonneg_left hmul (le_of_lt Real.pi_pos)
    calc
      ibpKernel n v = Real.exp (v - Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) := rfl
      _ ≤ Real.exp (v - Real.pi * Real.exp (4 * v)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      _ ≤ Real.exp (1 / 4) * Real.exp (-(1 : ℝ) * v ^ 2) := by
        simpa [one_mul] using
          exp_linear_superexp_gaussian_bound (c := 1) (by norm_num) (by norm_num) hv
  have ibpKernel5_bound (v : ℝ) (hv : 0 ≤ v) :
      Real.exp (5 * v) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) ≤
        Real.exp (5 / 4) * Real.exp (-(1 : ℝ) * v ^ 2) := by
    have hmul : Real.exp (4 * v) ≤ (n : ℝ) ^ 2 * Real.exp (4 * v) := by
      simpa using mul_le_mul_of_nonneg_right hn_sq (le_of_lt (Real.exp_pos (4 * v)))
    have hpi : Real.pi * Real.exp (4 * v) ≤ Real.pi * ((n : ℝ) ^ 2 * Real.exp (4 * v)) := by
      exact mul_le_mul_of_nonneg_left hmul (le_of_lt Real.pi_pos)
    calc
      Real.exp (5 * v) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) =
          Real.exp (5 * v - Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) := by
            rw [show 5 * v - Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v) =
                5 * v + (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) by ring]
            rw [← Real.exp_add]
      _ ≤ Real.exp (5 * v - Real.pi * Real.exp (4 * v)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      _ ≤ Real.exp (5 / 4) * Real.exp (-(1 : ℝ) * v ^ 2) := by
        simpa using exp_linear_superexp_gaussian_bound (c := 5) (by norm_num) (by norm_num) hv
  have ibpKernel9_bound (v : ℝ) (hv : 0 ≤ v) :
      Real.exp (9 * v) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) ≤
        Real.exp (9 / 4) * Real.exp (-(1 : ℝ) * v ^ 2) := by
    have hmul : Real.exp (4 * v) ≤ (n : ℝ) ^ 2 * Real.exp (4 * v) := by
      simpa using mul_le_mul_of_nonneg_right hn_sq (le_of_lt (Real.exp_pos (4 * v)))
    have hpi : Real.pi * Real.exp (4 * v) ≤ Real.pi * ((n : ℝ) ^ 2 * Real.exp (4 * v)) := by
      exact mul_le_mul_of_nonneg_left hmul (le_of_lt Real.pi_pos)
    calc
      Real.exp (9 * v) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) =
          Real.exp (9 * v - Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) := by
            rw [show 9 * v - Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v) =
                9 * v + (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) by ring]
            rw [← Real.exp_add]
      _ ≤ Real.exp (9 * v - Real.pi * Real.exp (4 * v)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      _ ≤ Real.exp (9 / 4) * Real.exp (-(1 : ℝ) * v ^ 2) := by
        simpa using exp_linear_superexp_gaussian_bound (c := 9) (by norm_num) (by norm_num) hv
  have gaussian_tendsto_zero (C : ℝ) :
      Tendsto (fun v : ℝ => C * Real.exp (-(1 : ℝ) * v ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun v : ℝ => v ^ 2) atTop atTop := by
      simpa using tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
    have hneg : Tendsto (fun v : ℝ => -(1 : ℝ) * v ^ 2) atTop atBot := by
      simpa using hsq.neg.const_mul 1
    simpa [zero_mul] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
  have ibpKernel_tendsto_zero : Tendsto (ibpKernel n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (gaussian_tendsto_zero (Real.exp (1 / 4)))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (ibpKernel_nonneg n v)]
    exact ibpKernel_bound v hv
  have ibpKernel'_bound (v : ℝ) (hv : 0 ≤ v) :
      ‖ibpKernel' n v‖ ≤
        (Real.exp (1 / 4) + 4 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 / 4)) *
          Real.exp (-(1 : ℝ) * v ^ 2) := by
    rw [ibpKernel', Real.norm_eq_abs, abs_mul, abs_of_nonneg (ibpKernel_nonneg n v)]
    have habs : |1 - 4 * Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)| ≤
        1 + 4 * Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v) := by
      have hc : 0 ≤ 4 * Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v) := by positivity
      rw [abs_le]
      constructor <;> nlinarith
    have h4prod : Real.exp (4 * v) * ibpKernel n v =
        Real.exp (5 * v) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) := by
      rw [ibpKernel_eq_prod]
      calc
        Real.exp (4 * v) *
            (Real.exp v * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v))) =
            (Real.exp (4 * v) * Real.exp v) *
              Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) := by ring
        _ = Real.exp (5 * v) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) := by
            rw [← Real.exp_add]
            ring_nf
    calc
      |1 - 4 * Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)| * ibpKernel n v ≤
          (1 + 4 * Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) * ibpKernel n v := by
            exact mul_le_mul_of_nonneg_right habs (ibpKernel_nonneg n v)
      _ = ibpKernel n v + 4 * Real.pi * (n : ℝ) ^ 2 * (Real.exp (4 * v) * ibpKernel n v) := by ring
      _ = ibpKernel n v + 4 * Real.pi * (n : ℝ) ^ 2 *
            (Real.exp (5 * v) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v))) := by rw [h4prod]
      _ ≤ Real.exp (1 / 4) * Real.exp (-(1 : ℝ) * v ^ 2) +
            4 * Real.pi * (n : ℝ) ^ 2 * (Real.exp (5 / 4) * Real.exp (-(1 : ℝ) * v ^ 2)) := by
              exact add_le_add (ibpKernel_bound v hv)
                (mul_le_mul_of_nonneg_left (ibpKernel5_bound v hv) (by positivity))
      _ = (Real.exp (1 / 4) + 4 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 / 4)) *
            Real.exp (-(1 : ℝ) * v ^ 2) := by ring
  have ibpKernel'_tendsto_zero : Tendsto (ibpKernel' n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (gaussian_tendsto_zero (Real.exp (1 / 4) + 4 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 / 4)))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
    exact ibpKernel'_bound v hv
  have g_hasDerivAt (v : ℝ) :
      HasDerivAt g ((((1 + τ ^ 2) * ibpKernel n v + 8 * phi_term n v) * Real.cos (τ * v))) v := by
    have hcos : HasDerivAt (fun x : ℝ => Real.cos (τ * x)) (-τ * Real.sin (τ * v)) v := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (Real.hasDerivAt_cos (τ * v)).comp v ((hasDerivAt_id v).const_mul τ)
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (τ * x)) (τ * Real.cos (τ * v)) v := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (Real.hasDerivAt_sin (τ * v)).comp v ((hasDerivAt_id v).const_mul τ)
    have hg1 := (ibpKernel'_hasDerivAt n v).mul hcos
    have hg2 := ((ibpKernel_hasDerivAt n v).const_mul τ).mul hsin
    convert hg1.add hg2 using 1
    rw [ibpKernel_second_deriv_eq_self_add_phi]
    ring
  have gh1_tendsto_zero : Tendsto (fun v : ℝ => ibpKernel' n v * Real.cos (τ * v)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall ?_)
      (by simpa using ibpKernel'_tendsto_zero.norm)
    intro v
    have hcos : ‖Real.cos (τ * v)‖ ≤ 1 := by simpa using abs_cos_le_one (τ * v)
    calc
      ‖ibpKernel' n v * Real.cos (τ * v)‖ = ‖ibpKernel' n v‖ * ‖Real.cos (τ * v)‖ := by rw [norm_mul]
      _ ≤ ‖ibpKernel' n v‖ * 1 := by exact mul_le_mul_of_nonneg_left hcos (norm_nonneg _)
      _ = ‖ibpKernel' n v‖ := by ring
  have gh2_tendsto_zero : Tendsto (fun v : ℝ => τ * ibpKernel n v * Real.sin (τ * v)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall ?_)
      (by simpa [mul_comm] using (ibpKernel_tendsto_zero.norm).const_mul ‖τ‖)
    intro v
    have hsin : ‖Real.sin (τ * v)‖ ≤ 1 := by simpa using abs_sin_le_one (τ * v)
    calc
      ‖τ * ibpKernel n v * Real.sin (τ * v)‖ = ‖τ‖ * ‖ibpKernel n v‖ * ‖Real.sin (τ * v)‖ := by
        rw [norm_mul, norm_mul]
      _ ≤ ‖τ‖ * ‖ibpKernel n v‖ * 1 := by
        exact mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = ‖τ‖ * ‖ibpKernel n v‖ := by ring
  have g_tendsto_zero : Tendsto g atTop (𝓝 0) := by
    simpa [g] using gh1_tendsto_zero.add gh2_tendsto_zero
  have phi_bound (v : ℝ) (hv : 0 ≤ v) :
      ‖phi_term n v‖ ≤ ((2 * Real.pi ^ 2 * (n : ℝ) ^ 4 + 3 * Real.pi * (n : ℝ) ^ 2) * Real.exp (9 / 4)) *
        Real.exp (-(1 : ℝ) * v ^ 2) := by
    rw [Real.norm_eq_abs, phi_term, abs_mul, abs_of_pos (Real.exp_pos _)]
    have ha : 0 ≤ 2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * v) := by positivity
    have hb : 0 ≤ 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * v) := by positivity
    have htri :
        |2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * v) - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * v)| ≤
          2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * v) + 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * v) := by
      rw [abs_le]
      constructor <;> nlinarith
    have h5le9 : Real.exp (5 / 4) ≤ Real.exp (9 / 4) := by
      exact Real.exp_le_exp.mpr (by norm_num)
    have h5_bound' :
        Real.exp (5 * v) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) ≤
          Real.exp (9 / 4) * Real.exp (-(1 : ℝ) * v ^ 2) := by
      calc
        Real.exp (5 * v) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) ≤
            Real.exp (5 / 4) * Real.exp (-(1 : ℝ) * v ^ 2) := ibpKernel5_bound v hv
        _ ≤ Real.exp (9 / 4) * Real.exp (-(1 : ℝ) * v ^ 2) := by
            exact mul_le_mul_of_nonneg_right h5le9 (by positivity)
    calc
      |2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * v) - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * v)| *
          Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) ≤
        (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * v) + 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * v)) *
          Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v)) := by
            exact mul_le_mul_of_nonneg_right htri (by positivity)
      _ = 2 * Real.pi ^ 2 * (n : ℝ) ^ 4 *
            (Real.exp (9 * v) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v))) +
          3 * Real.pi * (n : ℝ) ^ 2 *
            (Real.exp (5 * v) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v))) := by ring
      _ ≤ 2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * (Real.exp (9 / 4) * Real.exp (-(1 : ℝ) * v ^ 2)) +
            3 * Real.pi * (n : ℝ) ^ 2 * (Real.exp (9 / 4) * Real.exp (-(1 : ℝ) * v ^ 2)) := by
              exact add_le_add
                (mul_le_mul_of_nonneg_left (ibpKernel9_bound v hv) (by positivity))
                (mul_le_mul_of_nonneg_left h5_bound' (by positivity))
      _ = ((2 * Real.pi ^ 2 * (n : ℝ) ^ 4 + 3 * Real.pi * (n : ℝ) ^ 2) * Real.exp (9 / 4)) *
            Real.exp (-(1 : ℝ) * v ^ 2) := by ring
  have hcontKernel : Continuous (ibpKernel n) := by
    unfold ibpKernel
    fun_prop
  have h_int : IntegrableOn (fun v : ℝ => ibpKernel n v * Real.cos (τ * v)) (Set.Ioi (0 : ℝ)) := by
    let C : ℝ := Real.exp (1 / 4)
    have hdom : Integrable (fun v : ℝ => C * Real.exp (-(1 : ℝ) * v ^ 2)) :=
      (integrable_exp_neg_mul_sq one_pos).const_mul C
    change Integrable (fun v : ℝ => ibpKernel n v * Real.cos (τ * v)) (volume.restrict (Set.Ioi (0 : ℝ)))
    refine Integrable.mono' (hdom.mono_measure Measure.restrict_le_self)
      ((hcontKernel.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    have hcos : |Real.cos (τ * v)| ≤ 1 := abs_cos_le_one _
    calc
      ‖ibpKernel n v * Real.cos (τ * v)‖ = ibpKernel n v * |Real.cos (τ * v)| := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ibpKernel_nonneg n v)]
      _ ≤ ibpKernel n v * 1 := by exact mul_le_mul_of_nonneg_left hcos (ibpKernel_nonneg n v)
      _ = ibpKernel n v := by ring
      _ ≤ C * Real.exp (-(1 : ℝ) * v ^ 2) := by simpa [C] using ibpKernel_bound v (le_of_lt hv)
  have phi_int : IntegrableOn (fun v : ℝ => Real.cos (τ * v) * phi_term n v) (Set.Ioi (0 : ℝ)) := by
    let C : ℝ := ((2 * Real.pi ^ 2 * (n : ℝ) ^ 4 + 3 * Real.pi * (n : ℝ) ^ 2) * Real.exp (9 / 4))
    have hdom : Integrable (fun v : ℝ => C * Real.exp (-(1 : ℝ) * v ^ 2)) :=
      (integrable_exp_neg_mul_sq one_pos).const_mul C
    change Integrable (fun v : ℝ => Real.cos (τ * v) * phi_term n v) (volume.restrict (Set.Ioi (0 : ℝ)))
    refine Integrable.mono' (hdom.mono_measure Measure.restrict_le_self)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul (phi_term_continuous n) |>.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    have hcos : |Real.cos (τ * v)| ≤ 1 := abs_cos_le_one _
    calc
      ‖Real.cos (τ * v) * phi_term n v‖ = |Real.cos (τ * v)| * ‖phi_term n v‖ := by
        rw [norm_mul, Real.norm_eq_abs]
      _ ≤ 1 * ‖phi_term n v‖ := by exact mul_le_mul_of_nonneg_right hcos (norm_nonneg _)
      _ = ‖phi_term n v‖ := by ring
      _ ≤ C * Real.exp (-(1 : ℝ) * v ^ 2) := by simpa [C] using phi_bound v (le_of_lt hv)
  have gderiv_int : IntegrableOn
      (fun v : ℝ => (((1 + τ ^ 2) * ibpKernel n v + 8 * phi_term n v) * Real.cos (τ * v)))
      (Set.Ioi (0 : ℝ)) := by
    have haux : IntegrableOn
        (fun v : ℝ => (1 + τ ^ 2) * (ibpKernel n v * Real.cos (τ * v)) + 8 * (Real.cos (τ * v) * phi_term n v))
        (Set.Ioi (0 : ℝ)) := (h_int.const_mul _).add (phi_int.const_mul _)
    refine haux.congr_fun ?_ measurableSet_Ioi
    intro v hv
    ring
  have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := 0) (f := g)
    (f' := fun v => (((1 + τ ^ 2) * ibpKernel n v + 8 * phi_term n v) * Real.cos (τ * v)))
    (fun v _ => g_hasDerivAt v) gderiv_int g_tendsto_zero
  have hg0 : g 0 = (1 - 4 * Real.pi * (n : ℝ) ^ 2) * Real.exp (-Real.pi * (n : ℝ) ^ 2) := by
    simp [g, ibpKernel'_zero, ibpKernel_zero]
  rw [hg0] at hFTC
  have hsplit :
      ∫ v in Set.Ioi (0 : ℝ), (((1 + τ ^ 2) * ibpKernel n v + 8 * phi_term n v) * Real.cos (τ * v)) =
        ((1 + τ ^ 2) * ∫ v in Set.Ioi (0 : ℝ), ibpKernel n v * Real.cos (τ * v)) +
        (8 * ∫ v in Set.Ioi (0 : ℝ), Real.cos (τ * v) * phi_term n v) := by
    have hsum :
        ∫ v in Set.Ioi (0 : ℝ), (1 + τ ^ 2) * (ibpKernel n v * Real.cos (τ * v)) + 8 * (Real.cos (τ * v) * phi_term n v) =
          (∫ v in Set.Ioi (0 : ℝ), (1 + τ ^ 2) * (ibpKernel n v * Real.cos (τ * v))) +
            (∫ v in Set.Ioi (0 : ℝ), 8 * (Real.cos (τ * v) * phi_term n v)) := by
      simpa using integral_add (h_int.const_mul (1 + τ ^ 2)) (phi_int.const_mul 8)
    calc
      ∫ v in Set.Ioi (0 : ℝ), (((1 + τ ^ 2) * ibpKernel n v + 8 * phi_term n v) * Real.cos (τ * v)) =
          ∫ v in Set.Ioi (0 : ℝ), ((1 + τ ^ 2) * (ibpKernel n v * Real.cos (τ * v)) +
            8 * (Real.cos (τ * v) * phi_term n v)) := by
            refine setIntegral_congr_fun measurableSet_Ioi ?_
            intro v hv
            ring
      _ = (∫ v in Set.Ioi (0 : ℝ), (1 + τ ^ 2) * (ibpKernel n v * Real.cos (τ * v))) +
        (∫ v in Set.Ioi (0 : ℝ), 8 * (Real.cos (τ * v) * phi_term n v)) := by
        exact hsum
      _ = ((1 + τ ^ 2) * ∫ v in Set.Ioi (0 : ℝ), ibpKernel n v * Real.cos (τ * v)) +
        (8 * ∫ v in Set.Ioi (0 : ℝ), Real.cos (τ * v) * phi_term n v) := by
        rw [integral_const_mul, integral_const_mul]
  rw [hsplit] at hFTC
  have hk_eq :
      ∫ v in Set.Ioi (0 : ℝ), ibpKernel n v * Real.cos (τ * v) =
        ∫ v in Set.Ioi (0 : ℝ), Real.exp v * Real.cos (τ * v) * Real.exp (-Real.pi * (↑n)^2 * Real.exp (4 * v)) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro v hv
    show ibpKernel n v * Real.cos (τ * v) =
      Real.exp v * Real.cos (τ * v) * Real.exp (-Real.pi * (↑n)^2 * Real.exp (4 * v))
    rw [ibpKernel_eq_prod]
    ring
  have hfinal :
      -(1 + τ ^ 2) * ∫ v in Set.Ioi (0 : ℝ), ibpKernel n v * Real.cos (τ * v) =
        ((1 - 4 * Real.pi * (n : ℝ) ^ 2) * Real.exp (-Real.pi * (n : ℝ) ^ 2)) +
        (8 * ∫ v in Set.Ioi (0 : ℝ), Real.cos (τ * v) * phi_term n v) := by
    let I : ℝ := ∫ v in Set.Ioi (0 : ℝ), ibpKernel n v * Real.cos (τ * v)
    let J : ℝ := ∫ v in Set.Ioi (0 : ℝ), Real.cos (τ * v) * phi_term n v
    let c : ℝ := (1 - 4 * Real.pi * (n : ℝ) ^ 2) * Real.exp (-Real.pi * (n : ℝ) ^ 2)
    have hFTC'' :
        (((1 + τ ^ 2) * ∫ v in Set.Ioi (0 : ℝ), ibpKernel n v * Real.cos (τ * v)) +
          8 * ∫ v in Set.Ioi (0 : ℝ), Real.cos (τ * v) * phi_term n v) = -c := by
      simpa [I, J, c] using hFTC
    have hFTC' :
        ((1 + τ ^ 2) * I) + 8 * J = -c := by
      simpa [I, J] using hFTC''
    have hstep : -(1 + τ ^ 2) * I = -((1 + τ ^ 2) * I + 8 * J) + 8 * J := by
      ring_nf
    calc
      -(1 + τ ^ 2) * ∫ v in Set.Ioi (0 : ℝ), ibpKernel n v * Real.cos (τ * v) = -(1 + τ ^ 2) * I := by simp [I]
      _ = -((1 + τ ^ 2) * I + 8 * J) + 8 * J := hstep
      _ = c + 8 * J := by rw [hFTC']; ring_nf
      _ = ((1 - 4 * Real.pi * (n : ℝ) ^ 2) * Real.exp (-Real.pi * (n : ℝ) ^ 2)) +
        (8 * ∫ v in Set.Ioi (0 : ℝ), Real.cos (τ * v) * phi_term n v) := by simp [J, c]
  calc
    -(1 + τ ^ 2) * ∫ v in Set.Ioi (0 : ℝ),
        Real.exp v * Real.cos (τ * v) * Real.exp (-Real.pi * (↑n)^2 * Real.exp (4 * v))
        = -(1 + τ ^ 2) * ∫ v in Set.Ioi (0 : ℝ), ibpKernel n v * Real.cos (τ * v) := by rw [hk_eq]
        _ = ((1 - 4 * Real.pi * (n : ℝ) ^ 2) * Real.exp (-Real.pi * (n : ℝ) ^ 2)) +
          (8 * ∫ v in Set.Ioi (0 : ℝ), Real.cos (τ * v) * phi_term n v) := hfinal
        _ = (1 - 4 * Real.pi * (n : ℝ) ^ 2) * Real.exp (-Real.pi * (n : ℝ) ^ 2) +
          8 * ∫ v in Set.Ioi (0 : ℝ), Real.cos (τ * v) * phi_term n v := by rfl

/-- **C. Theta boundary cancellation.** The boundary terms from the IBP sum to exactly −1/2,
which cancels the +1/2 constant in the xi function definition.

  `∑_{n≥1} (1 − 4πn²) e^{−πn²} = −1/2`

This follows from the Jacobi theta functional equation `θ(1/t) = √t·θ(t)` differentiated at t=1,
giving `θ'(1) = −θ(1)/4`. Combined with `∑e^{−πn²} = (θ(1)−1)/2` and
`∑n²e^{−πn²} = θ(1)/(8π)`, we get the identity. -/
theorem theta_boundary_cancellation :
    ∑' (n : ℕ), ((1 - 4 * Real.pi * (↑(n+1) : ℝ)^2) *
      Real.exp (-Real.pi * (↑(n+1) : ℝ)^2)) = -1/2 :=
  _root_.theta_boundary_cancellation

/-! ## 8d. Assembling Mellin, IBP, and theta cancellation -/

/-- **The Mellin-to-cosine bridge.** Assembles parts A, B, C to connect the
Mellin integral to the cosine integral of the full carrier.

From the algebraic reduction (§5):
  `riemannXi(1/2+iτ/2) = -(1+τ²)/16 · mellin(f_modif)(1/4+iτ/4) + 1/2`

Using A: `mellin(...) = 16·∑∫h_n cos`
Using B: `-{(1+τ²)·∫h_n cos} = boundary_n + 8·∫cos·phi_term_n`
Using C: `∑boundary_n = -1/2`

Assembly outline (all steps use only A, B, C):
1. `-(1+τ²) · 16 · ∑∫h_n cos / 16 + 1/2`  (by A)
2. `= -(1+τ²) · ∑∫h_n cos + 1/2`
3. `= ∑[boundary_n + 8∫cos·ϕ_n] + 1/2`      (by B, tsum_mul_left + tsum_congr)
4. `= -1/2 + 8·∑∫cos·ϕ_n + 1/2`              (by C, Summable.tsum_add)
5. `= 8·∑∫cos·ϕ_n`
6. `= 2·∫cos·4·∑ϕ_n`                          (integral_tsum + Tonelli)
7. `= 2·∫cos·Φ = ∫cos·Φ(|·|)`                 (integral_comp_abs)

**Status:** Steps 3–7 require Summable.tsum_add (for step 4) and
`integral_tsum` (for step 6), both needing summability of `∫|cos·ϕ_n|`
which follows from `∫Φ < ∞` via Tonelli. Not yet formalized. -/
theorem mellin_cosine_bridge (τ : ℝ) :
    -(1 + (↑τ : ℂ)^2) / 16 * mellin P.f_modif (1/4 + I * ↑τ / 4) + 1/2 =
    ↑(∫ u : ℝ, Real.cos (τ * u) * phi_carrier |u|) := by
  let hInt : ℕ → ℝ := fun n =>
    ∫ v in Set.Ioi (0 : ℝ),
      Real.exp v * Real.cos (τ * v) *
        Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * Real.exp (4 * v))
  let boundary : ℕ → ℝ := fun n =>
    (1 - 4 * Real.pi * (↑(n + 1) : ℝ) ^ 2) * Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2)
  let carrierInt : ℕ → ℝ := fun n =>
    ∫ v in Set.Ioi (0 : ℝ), Real.cos (τ * v) * phi_term (n + 1) v
  have hPhiIoi : Integrable (fun u : ℝ => phi_carrier u) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hAbsIoi : IntegrableOn (fun u : ℝ => phi_carrier |u|) (Set.Ioi (0 : ℝ)) :=
      phi_carrier_abs_integrable.integrableOn
    change IntegrableOn (fun u : ℝ => phi_carrier u) (Set.Ioi (0 : ℝ))
    refine hAbsIoi.congr_fun ?_ measurableSet_Ioi
    intro u hu
    have hu0 : 0 < u := hu
    simp [abs_of_pos hu0]
  have hSeriesInt : Integrable
      (fun u : ℝ => ∑' n : ℕ, phi_term (n + 1) u)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ((hPhiIoi.const_mul (1 / 4 : ℝ)).congr (Eventually.of_forall ?_))
    intro u
    have hsum_eq : (∑' n : ℕ, phi_term (n + 1) u) = (1 / 4 : ℝ) * phi_carrier u := by
      rw [phi_carrier]
      ring
    exact hsum_eq.symm
  have hCarrierHasSum :
      HasSum
        (fun n : ℕ => ∫ v in Set.Ioi (0 : ℝ), Real.cos (τ * v) * phi_term (n + 1) v)
        (∫ v in Set.Ioi (0 : ℝ), Real.cos (τ * v) * ∑' n : ℕ, phi_term (n + 1) v) := by
    let F : ℕ → ℝ → ℝ := fun n v => Real.cos (τ * v) * phi_term (n + 1) v
    have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) := by
      intro n
      exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (phi_term_continuous (n + 1))).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have h_bound : ∀ n, ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖F n v‖ ≤ phi_term (n + 1) v := by
      intro n
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with v hv
      have hcos : |Real.cos (τ * v)| ≤ 1 := abs_cos_le_one _
      have hphi_nonneg : 0 ≤ phi_term (n + 1) v :=
        phi_term_nonneg (Nat.succ_le_succ (Nat.zero_le n)) v (le_of_lt hv)
      calc
        ‖F n v‖ = |Real.cos (τ * v)| * phi_term (n + 1) v := by
          simp [F, Real.norm_eq_abs, abs_of_nonneg hphi_nonneg]
        _ ≤ 1 * phi_term (n + 1) v := by
          exact mul_le_mul_of_nonneg_right hcos hphi_nonneg
        _ = phi_term (n + 1) v := by ring
    have h_bound_summable :
        ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), Summable (fun n : ℕ => phi_term (n + 1) v) := by
      exact Eventually.of_forall fun v => phi_term_summable v
    have h_lim :
        ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))),
          HasSum (fun n : ℕ => F n v) (Real.cos (τ * v) * ∑' n : ℕ, phi_term (n + 1) v) := by
      exact Eventually.of_forall fun v => (phi_term_summable v).hasSum.mul_left (Real.cos (τ * v))
    simpa [carrierInt, F] using
      (MeasureTheory.hasSum_integral_of_dominated_convergence
        (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (bound := fun n v => phi_term (n + 1) v)
        hF_meas h_bound h_bound_summable hSeriesInt h_lim)
  have hCarrierSummable : Summable carrierInt := hCarrierHasSum.summable
  have hCarrierTsum :
      ∑' n : ℕ, carrierInt n =
        (1 / 4 : ℝ) * ∫ v in Set.Ioi (0 : ℝ), Real.cos (τ * v) * phi_carrier v := by
    calc
      ∑' n : ℕ, carrierInt n =
          ∫ v in Set.Ioi (0 : ℝ), Real.cos (τ * v) * ∑' n : ℕ, phi_term (n + 1) v := hCarrierHasSum.tsum_eq
      _ = ∫ v in Set.Ioi (0 : ℝ), (1 / 4 : ℝ) * (Real.cos (τ * v) * phi_carrier v) := by
          refine setIntegral_congr_fun measurableSet_Ioi ?_
          intro v hv
          have hsum_eq : (∑' n : ℕ, phi_term (n + 1) v) = (1 / 4 : ℝ) * phi_carrier v := by
            rw [phi_carrier]
            ring
          simp [hsum_eq]
          ring
      _ = (1 / 4 : ℝ) * ∫ v in Set.Ioi (0 : ℝ), Real.cos (τ * v) * phi_carrier v := by
          rw [integral_const_mul]
  have hBoundarySummable : Summable boundary := by
    have hs1 : Summable (fun n : ℕ => Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * 1)) :=
      summable_thetaSummand one_pos
    have hs2 : Summable (fun n : ℕ =>
        -Real.pi * (↑(n + 1) : ℝ) ^ 2 * Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * 1)) := by
      apply (summable_thetaSummand'_bound).of_norm_bounded
      intro n
      exact norm_thetaSummand'_le n (by norm_num)
    rw [show boundary = (fun n : ℕ =>
        Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * 1) +
        4 * (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * 1))) by
        funext n
        simp [boundary]
        ring]
    exact hs1.add (hs2.mul_left 4)
  have hSummedIbp :
      -(1 + τ ^ 2) * ∑' n : ℕ, hInt n = -1 / 2 + 8 * ∑' n : ℕ, carrierInt n := by
    calc
      -(1 + τ ^ 2) * ∑' n : ℕ, hInt n =
          ∑' n : ℕ, (-(1 + τ ^ 2) * hInt n) := by
            rw [tsum_mul_left]
      _ = ∑' n : ℕ, (boundary n + 8 * carrierInt n) := by
            apply tsum_congr
            intro n
            simpa [hInt, boundary, carrierInt] using
              ibp_carrier_identity (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) τ
      _ = (∑' n : ℕ, boundary n) + ∑' n : ℕ, 8 * carrierInt n := by
            rw [← hBoundarySummable.tsum_add (hCarrierSummable.mul_left 8)]
      _ = -1 / 2 + 8 * ∑' n : ℕ, carrierInt n := by
            rw [theta_boundary_cancellation, tsum_mul_left]
  have hAbsIntegral :
      ∫ u : ℝ, Real.cos (τ * u) * phi_carrier |u| =
        2 * ∫ u in Set.Ioi (0 : ℝ), Real.cos (τ * u) * phi_carrier u := by
    calc
      ∫ u : ℝ, Real.cos (τ * u) * phi_carrier |u| =
          ∫ u : ℝ, (fun x : ℝ => Real.cos (τ * x) * phi_carrier x) |u| := by
            refine integral_congr_ae (Eventually.of_forall fun u => ?_)
            show Real.cos (τ * u) * phi_carrier |u| =
              Real.cos (τ * |u|) * phi_carrier |u|
            by_cases hu : 0 ≤ u
            · rw [abs_of_nonneg hu]
            · have hu' : u < 0 := lt_of_not_ge hu
              rw [abs_of_neg hu', mul_neg, Real.cos_neg]
      _ = 2 * ∫ u in Set.Ioi (0 : ℝ), Real.cos (τ * u) * phi_carrier u := by
          simpa using (integral_comp_abs (f := fun x : ℝ => Real.cos (τ * x) * phi_carrier x))
  have hReal :
      -(1 + τ ^ 2) * ∑' n : ℕ, hInt n + 1 / 2 =
        ∫ u : ℝ, Real.cos (τ * u) * phi_carrier |u| := by
    calc
      -(1 + τ ^ 2) * ∑' n : ℕ, hInt n + 1 / 2 =
          (-1 / 2 + 8 * ∑' n : ℕ, carrierInt n) + 1 / 2 := by rw [hSummedIbp]
      _ = 8 * ∑' n : ℕ, carrierInt n := by ring
      _ = 2 * ∫ u in Set.Ioi (0 : ℝ), Real.cos (τ * u) * phi_carrier u := by
            rw [hCarrierTsum]
            ring
      _ = ∫ u : ℝ, Real.cos (τ * u) * phi_carrier |u| := by
            rw [hAbsIntegral]
  have hMellin := mellin_cosine_form τ
  calc
    -(1 + (↑τ : ℂ)^2) / 16 * mellin P.f_modif (1/4 + I * ↑τ / 4) + 1/2 =
        -(1 + (↑τ : ℂ)^2) / 16 * ↑(16 * ∑' n : ℕ, hInt n) + 1/2 := by
          rw [hMellin]
    _ = (↑((-(1 + τ ^ 2) * (∑' n : ℕ, hInt n) + 1 / 2) : ℝ) : ℂ) := by
      norm_num
      ring_nf
    _ = ↑(∫ u : ℝ, Real.cos (τ * u) * phi_carrier |u|) := by
      exact congrArg Complex.ofReal hReal

-- ═══════════════════════════════════════════════════════════════════
-- § 9. Assembly: xi_zero_cosine_repr proof
-- ═══════════════════════════════════════════════════════════════════

/-- **Proof of the cosine representation** using the Mellin-to-cosine bridge.

Combines the algebraic reduction from § 5 with the integral computation
from § 8 to prove `xi_zero_cosine_repr`. -/
theorem xi_zero_cosine_repr_via_mellin (τ : ℝ) :
    XiRepresentation.xi_zero_complex ↑τ =
    ↑(∫ u : ℝ, Real.cos (τ * u) * phi_carrier |u|) := by
  -- Step 1: algebraic reduction to Mellin
  have h_mellin := xi_zero_complex_eq_mellin (↑τ : ℂ)
  -- h_mellin : xi_zero_complex ↑τ = -(1+τ²)/16 · mellin(f_modif)(1/4+iτ/4) + 1/2
  -- Step 2: Mellin-to-cosine bridge
  have h_bridge := mellin_cosine_bridge τ
  -- Step 3: combine
  rw [h_mellin]
  -- Goal: -(1+↑τ²)/16 · mellin(...) + 1/2 = ↑(∫ cos(τu) Φ(|u|) du)
  -- The mellin result uses (↑τ : ℂ), bridge uses (↑τ : ℂ), need to match
  exact h_bridge

/-- The completed zeta at s = 1/2+iτ/2, expanded via the FE-pair. -/
theorem completed_zeta_at_half_plus_itau (τ : ℝ) :
    completedRiemannZeta₀ (1/2 + I * ↑τ / 2) =
      mellin P.f_modif ((1/2 + I * ↑τ / 2) / 2) / 2 := rfl

end SymSeq.MellinCosine
