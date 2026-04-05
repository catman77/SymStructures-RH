import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Mellin Transform Bounds: completedRiemannZeta₀ on Vertical Strips

We prove that `completedRiemannZeta₀` is bounded on any vertical strip,
via the Mellin representation through the abstract functional equation pair.

## Main results

* `completedRiemannZeta₀_bounded_on_strip` — `Λ₀` bounded on `{σ₁ ≤ Re(s) ≤ σ₂}`
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Complex MeasureTheory Set Filter Topology Real HurwitzZeta

namespace SymSeq.MellinBound

-- ═══════════════════════════════════════════════════════════════════
-- § 1. Setup
-- ═══════════════════════════════════════════════════════════════════

private abbrev P : WeakFEPair ℂ := hurwitzEvenFEPair (0 : UnitAddCircle)
private abbrev PS : StrongFEPair ℂ := P.toStrongFEPair

private theorem PS_mellinConvergent (s : ℂ) : MellinConvergent PS.f s :=
  (PS.hasMellin s).1

-- ═══════════════════════════════════════════════════════════════════
-- § 2. Pointwise rpow bound
-- ═══════════════════════════════════════════════════════════════════

/-- For `0 < t` and `a ≤ σ ≤ b`: `t^(σ-1) ≤ t^(a-1) + t^(b-1)`. -/
private theorem rpow_strip_bound {t : ℝ} (ht : 0 < t) {a b σ : ℝ}
    (ha : a ≤ σ) (hb : σ ≤ b) :
    t ^ (σ - 1) ≤ t ^ (a - 1) + t ^ (b - 1) := by
  rcases le_or_gt t 1 with h1 | h1
  · have : t ^ (σ - 1) ≤ t ^ (a - 1) :=
      rpow_le_rpow_of_exponent_ge ht h1 (by linarith)
    linarith [rpow_nonneg ht.le (b - 1)]
  · have : t ^ (σ - 1) ≤ t ^ (b - 1) :=
      rpow_le_rpow_of_exponent_le h1.le (by linarith)
    linarith [rpow_nonneg ht.le (a - 1)]

-- ═══════════════════════════════════════════════════════════════════
-- § 3. Main strip bound for the Mellin transform
-- ═══════════════════════════════════════════════════════════════════

/-- The norm of the Mellin integrand at complex `s` is bounded pointwise by the
integrands at real endpoints `a, b` whenever `a ≤ Re(s) ≤ b`. -/
private theorem norm_integrand_le {a b : ℝ} {s : ℂ}
    (ha : a ≤ s.re) (hb : s.re ≤ b) (t : ℝ) (ht : 0 < t) :
    ‖(↑t : ℂ) ^ (s - 1) • PS.f t‖ ≤
    ‖(↑t : ℂ) ^ ((↑a : ℂ) - 1) • PS.f t‖ + ‖(↑t : ℂ) ^ ((↑b : ℂ) - 1) • PS.f t‖ := by
  simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos ht]
  simp only [sub_re, one_re, ofReal_re]
  calc t ^ (s.re - 1) * ‖PS.f t‖
      ≤ (t ^ (a - 1) + t ^ (b - 1)) * ‖PS.f t‖ :=
        mul_le_mul_of_nonneg_right (rpow_strip_bound ht ha hb) (norm_nonneg _)
    _ = t ^ (a - 1) * ‖PS.f t‖ + t ^ (b - 1) * ‖PS.f t‖ := by ring

/-- `‖PS.Λ(s)‖` is bounded on any vertical strip. -/
theorem Λ_bounded_on_strip (a b : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖PS.Λ s‖ ≤ M := by
  set Ia := ∫ t in Ioi (0 : ℝ), ‖(↑t : ℂ) ^ ((↑a : ℂ) - 1) • PS.f t‖
  set Ib := ∫ t in Ioi (0 : ℝ), ‖(↑t : ℂ) ^ ((↑b : ℂ) - 1) • PS.f t‖
  refine ⟨Ia + Ib + 1, by positivity, fun s hsa hsb => ?_⟩
  have h1 : ‖PS.Λ s‖ ≤ ∫ t in Ioi (0 : ℝ), ‖(↑t : ℂ) ^ (s - 1) • PS.f t‖ := by
    show ‖mellin PS.f s‖ ≤ _; unfold mellin; exact norm_integral_le_integral_norm _
  have h2 : ∫ t in Ioi (0 : ℝ), ‖(↑t : ℂ) ^ (s - 1) • PS.f t‖ ≤ Ia + Ib := by
    have hf_int := (PS_mellinConvergent s).norm
    have ha_int := (PS_mellinConvergent (↑a)).norm
    have hb_int := (PS_mellinConvergent (↑b)).norm
    have h_mono : ∫ t in Ioi (0 : ℝ), ‖(↑t : ℂ) ^ (s - 1) • PS.f t‖ ≤
        ∫ t in Ioi (0 : ℝ),
        (‖(↑t : ℂ) ^ ((↑a : ℂ) - 1) • PS.f t‖ + ‖(↑t : ℂ) ^ ((↑b : ℂ) - 1) • PS.f t‖) := by
      apply setIntegral_mono_on hf_int (ha_int.add hb_int) measurableSet_Ioi
      intro t ht
      exact norm_integrand_le hsa hsb t (mem_Ioi.mp ht)
    have h_split : ∫ t in Ioi (0 : ℝ),
        (‖(↑t : ℂ) ^ ((↑a : ℂ) - 1) • PS.f t‖ + ‖(↑t : ℂ) ^ ((↑b : ℂ) - 1) • PS.f t‖) =
        Ia + Ib := integral_add ha_int hb_int
    linarith
  linarith

-- ═══════════════════════════════════════════════════════════════════
-- § 4. Main theorem for completedRiemannZeta₀
-- ═══════════════════════════════════════════════════════════════════

/-- **completedRiemannZeta₀ is bounded on any vertical strip.** -/
theorem completedRiemannZeta₀_bounded_on_strip (σ₁ σ₂ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
      ‖completedRiemannZeta₀ s‖ ≤ M := by
  obtain ⟨M, hM, hbound⟩ := Λ_bounded_on_strip (σ₁ / 2) (σ₂ / 2)
  refine ⟨M / 2 + 1, by positivity, fun s hs1 hs2 => ?_⟩
  -- completedRiemannZeta₀ s = PS.Λ (s / 2) / 2  (definitional chain)
  have h_eq : completedRiemannZeta₀ s = PS.Λ (s / 2) / 2 := rfl
  rw [h_eq, norm_div, Complex.norm_ofNat]
  have h_re1 : σ₁ / 2 ≤ (s / 2).re := by
    simp only [Complex.div_ofNat_re]; linarith
  have h_re2 : (s / 2).re ≤ σ₂ / 2 := by
    simp only [Complex.div_ofNat_re]; linarith
  have hb := hbound (s / 2) h_re1 h_re2
  have : ‖PS.Λ (s / 2)‖ / 2 ≤ M / 2 :=
    div_le_div_of_nonneg_right hb (by norm_num)
  linarith

end SymSeq.MellinBound
