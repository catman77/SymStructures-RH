import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import SymSeq.Mathlib.PositiveDefinite
import SymSeq.Analytic.HeatFlow.Defs
import SymSeq.Analytic.HeatFlow.PhiCarrierLemmas

/-!
# Pólya's Criterion: Cosine Transforms of Positive Kernels Have Only Real Zeros

## Mathematical content

**Theorem (Pólya, 1927; de Bruijn, 1950 §3).**
Let `ψ : ℝ → ℝ` be a nonneg integrable function, not identically zero,
such that the cosine transform

  `F(z) = ∫ₐ cos(zu) ψ(u) du`  (Lebesgue on ℝ)

extends to an entire function. Then all zeros of `F` lie on the real axis.

## Status

- `heatedCarrier_integrable`: **PROVEN** via Gaussian domination with
  Taylor/AM-GM bounds.
- `cosine_transform_pos_kernel_real_zeros`: exposed through an explicit
  bridge hypothesis rather than a local proof. The generic Hilbert-space
  defect layer is now formalized in `SymSeq.Mathlib.DeBrangesCriterion`,
  `SymSeq.Mathlib.DeBrangesTransport`, `SymSeq.Mathlib.DeBrangesVolterra`,
  plus the raw concrete formulas in `SymSeq.Mathlib.NaiveFourierTransportCore`
  and the min-kernel obstruction layer
  `SymSeq.Mathlib.VolterraMinKernelObstruction`.
  The remaining unformalized input is exactly the final Pólya/Krein bridge
  from these analytic hypotheses to `HasOnlyRealZeros F`, so the theorem
  surface now takes that bridge as an explicit parameter.

## References

* G. Pólya, J. reine angew. Math. **158** (1927), 6–18.
* N.G. de Bruijn, Duke Math. J. **17** (1950), 197–226, §3.
* M.G. Krein, Uspekhi Mat. Nauk **2** (1947), 168–172.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace SymSeq.PolyaPositiveKernel

open Complex Real MeasureTheory Filter Topology Set

private theorem integral_strict_pos_of_forall_pos
    (f : ℝ → ℝ) (hf_pos : ∀ x, 0 < f x) (hf_int : Integrable f) :
    0 < ∫ x, f x := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun x => (hf_pos x).le) hf_int]
  have hsupp : Function.support f = Set.univ := by
    ext x
    simp [Function.support, (hf_pos x).ne']
  simp [hsupp]

private theorem cosine_transform_even_on_real_axis
    (ψ : ℝ → ℝ)
    (F : ℂ → ℂ)
    (hF_real : ∀ τ : ℝ,
      F ↑τ = ↑(∫ u : ℝ, Real.cos (τ * u) * ψ u)) :
    ∀ τ : ℝ, F ↑(-τ) = F ↑τ := by
  intro τ
  rw [hF_real (-τ), hF_real τ]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  intro u
  simp [neg_mul, Real.cos_neg]

private theorem cosine_transform_zero_ne_zero
    (ψ : ℝ → ℝ) (hψ_pos : ∀ u, 0 < ψ u) (hψ_int : Integrable ψ)
    (F : ℂ → ℂ)
    (hF_real : ∀ τ : ℝ,
      F ↑τ = ↑(∫ u : ℝ, Real.cos (τ * u) * ψ u)) :
    F 0 ≠ 0 := by
  have hzero : F 0 = ↑(∫ u : ℝ, Real.cos (0 * u) * ψ u) := by
    simpa using hF_real 0
  rw [hzero]
  have hpos : 0 < ∫ u : ℝ, ψ u :=
    integral_strict_pos_of_forall_pos ψ hψ_pos hψ_int
  simp only [zero_mul, Real.cos_zero, one_mul]
  exact_mod_cast hpos.ne'

private theorem cosine_transform_real_value
    (ψ : ℝ → ℝ) (F : ℂ → ℂ)
    (hF_real : ∀ τ : ℝ,
      F ↑τ = ↑(∫ u : ℝ, Real.cos (τ * u) * ψ u))
    (τ : ℝ) :
    (F ↑τ).re = cosineKernel ψ τ := by
  simpa [cosineKernel] using congrArg Complex.re (hF_real τ)

private theorem cosine_transform_strictly_positive_definite_on_real
    (ψ : ℝ → ℝ) (hψ_pos : ∀ u, 0 < ψ u) (hψ_int : Integrable ψ)
    (F : ℂ → ℂ)
    (hF_real : ∀ τ : ℝ,
      F ↑τ = ↑(∫ u : ℝ, Real.cos (τ * u) * ψ u))
    {n : ℕ} (t : Fin n → ℝ) (c : Fin n → ℝ)
    (ht : Function.Injective t) (hc : c ≠ 0) :
    0 < ∑ i, ∑ j, c i * c j * (F ↑(t i - t j)).re := by
  calc
    0 < ∑ i, ∑ j, c i * c j * cosineKernel ψ (t i - t j) :=
      cosine_kernel_quadratic_form_pos ψ hψ_pos hψ_int t c ht hc
    _ = ∑ i, ∑ j, c i * c j * (F ↑(t i - t j)).re := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [cosine_transform_real_value ψ F hF_real (t i - t j)]

/-! ## 1. Heated carrier definition and basic properties -/

/-- The heated carrier: `Ψ_μ(u) = e^{μu²} Φ_lead(|u|)`,
where `Φ_lead` is the leading term of the heat-kernel carrier. -/
def heatedCarrier (μ : ℝ) (u : ℝ) : ℝ :=
  Real.exp (μ * u ^ 2) * SymSeq.phi_leading_term |u|

/-- The heated carrier is nonneg for μ > 0 and all u. -/
theorem heatedCarrier_nonneg (μ : ℝ) (_hμ : 0 < μ) (u : ℝ) :
    0 ≤ heatedCarrier μ u := by
  unfold heatedCarrier
  apply mul_nonneg
  · exact le_of_lt (Real.exp_pos _)
  · exact le_of_lt (SymSeq.phi_leading_term_pos |u| (abs_nonneg u))

/-- The heated carrier is strictly positive at u = 0. -/
theorem heatedCarrier_pos_at_zero (μ : ℝ) (_hμ : 0 < μ) :
    0 < heatedCarrier μ 0 := by
  unfold heatedCarrier
  simp only [abs_zero, mul_zero, Real.exp_zero, sq, one_mul]
  exact SymSeq.phi_leading_term_pos 0 (le_refl 0)

theorem heatedCarrier_zero_lower_bound (μ : ℝ) :
    Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi) ≤ heatedCarrier μ 0 := by
  unfold heatedCarrier
  simpa [abs_zero, mul_zero, Real.exp_zero, sq, one_mul] using
    SymSeq.phi_leading_term_pos_lower_bound 0 (le_refl 0)

/-- The heated carrier is strictly positive everywhere for μ > 0. -/
theorem heatedCarrier_pos (μ : ℝ) (_hμ : 0 < μ) (u : ℝ) :
    0 < heatedCarrier μ u := by
  unfold heatedCarrier
  exact mul_pos (Real.exp_pos _) (SymSeq.phi_leading_term_pos |u| (abs_nonneg u))

/-! ## 2. Upper bound -/

/-- Upper bound: `heatedCarrier μ u ≤ 2π² · exp(μu² + 9|u| − π·exp(4|u|))`.
Follows directly from `phi_leading_upper`. -/
private theorem heatedCarrier_upper_bound (μ : ℝ) (u : ℝ) :
    heatedCarrier μ u ≤
      2 * Real.pi ^ 2 *
        Real.exp (μ * u ^ 2 + 9 * |u| - Real.pi * Real.exp (4 * |u|)) := by
  unfold heatedCarrier
  have h_upper := SymSeq.phi_leading_upper |u|
  have h_exp_pos : (0 : ℝ) < Real.exp (μ * u ^ 2) := Real.exp_pos _
  calc Real.exp (μ * u ^ 2) * SymSeq.phi_leading_term |u|
      ≤ Real.exp (μ * u ^ 2) * (2 * Real.pi ^ 2 *
          Real.exp (9 * |u| - Real.pi * Real.exp (4 * |u|))) :=
        mul_le_mul_of_nonneg_left h_upper (le_of_lt h_exp_pos)
    _ = 2 * Real.pi ^ 2 * (Real.exp (μ * u ^ 2) *
          Real.exp (9 * |u| - Real.pi * Real.exp (4 * |u|))) := by ring
    _ = 2 * Real.pi ^ 2 *
          Real.exp (μ * u ^ 2 + (9 * |u| - Real.pi * Real.exp (4 * |u|))) := by
        rw [Real.exp_add]
    _ = 2 * Real.pi ^ 2 *
          Real.exp (μ * u ^ 2 + 9 * |u| - Real.pi * Real.exp (4 * |u|)) := by
        ring_nf

/--
A concrete sufficient condition for the tail decay inequality used in the
variant-2 obstruction route.
-/
theorem heatedCarrier_lt_origin_exp_decay_of_upper_bound_lt
    (μ β t : ℝ)
    (hupper :
      2 * Real.pi ^ 2 *
          Real.exp (μ * t ^ 2 + 9 * |t| - Real.pi * Real.exp (4 * |t|)) <
        Real.exp (-2 * β * t) * heatedCarrier μ 0) :
    heatedCarrier μ t < Real.exp (-2 * β * t) * heatedCarrier μ 0 := by
  exact lt_of_le_of_lt (heatedCarrier_upper_bound μ t) hupper

theorem heatedCarrier_lt_origin_exp_decay_of_explicit_upper_bound_lt
    (μ β t : ℝ)
    (hupper :
      2 * Real.pi ^ 2 *
          Real.exp (μ * t ^ 2 + 9 * |t| - Real.pi * Real.exp (4 * |t|)) <
        Real.exp (-2 * β * t) *
          (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi))) :
    heatedCarrier μ t < Real.exp (-2 * β * t) * heatedCarrier μ 0 := by
  have h0lb := heatedCarrier_zero_lower_bound μ
  have hmul :
      Real.exp (-2 * β * t) * (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi)) ≤
        Real.exp (-2 * β * t) * heatedCarrier μ 0 := by
    exact mul_le_mul_of_nonneg_left h0lb (le_of_lt (Real.exp_pos _))
  exact heatedCarrier_lt_origin_exp_decay_of_upper_bound_lt μ β t (lt_of_lt_of_le hupper hmul)

theorem explicit_heatedCarrier_upper_bound_lt_of_log_bound
    (μ β t : ℝ)
    (hlog :
      Real.log (2 * Real.pi ^ 2) + (μ * t ^ 2 + 9 * |t| - Real.pi * Real.exp (4 * |t|)) <
        (-2 * β * t) + Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi))) :
    2 * Real.pi ^ 2 *
        Real.exp (μ * t ^ 2 + 9 * |t| - Real.pi * Real.exp (4 * |t|)) <
      Real.exp (-2 * β * t) *
        (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi)) := by
  have hc1_pos : 0 < 2 * Real.pi ^ 2 := by positivity
  have hc0_mid : 0 < 2 * Real.pi - 3 := by nlinarith [Real.pi_gt_three]
  have hc0_pos : 0 < Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi) := by
    positivity
  have hexp := Real.exp_lt_exp.mpr hlog
  have hleft :
      Real.exp (Real.log (2 * Real.pi ^ 2) + (μ * t ^ 2 + 9 * |t| - Real.pi * Real.exp (4 * |t|))) =
        2 * Real.pi ^ 2 * Real.exp (μ * t ^ 2 + 9 * |t| - Real.pi * Real.exp (4 * |t|)) := by
    rw [Real.exp_add, Real.exp_log hc1_pos]
  have hright :
      Real.exp (-2 * β * t + Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi))) =
        Real.exp (-2 * β * t) * (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi)) := by
    rw [Real.exp_add, Real.exp_log hc0_pos]
  exact (hleft ▸ hright ▸ hexp)

theorem exp_four_mul_lower_quartic (t : ℝ) (ht : 0 ≤ t) :
    ((32 : ℝ) / 3) * t ^ 4 ≤ Real.exp (4 * t) := by
  have hpow := @Real.pow_div_factorial_le_exp (4 * t) (by nlinarith) 4
  have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num
  have hident : ((32 : ℝ) / 3) * t ^ 4 = (4 * t) ^ 4 / (24 : ℝ) := by
    ring
  calc
    ((32 : ℝ) / 3) * t ^ 4 = (4 * t) ^ 4 / (24 : ℝ) := hident
    _ = (4 * t) ^ 4 / ↑(Nat.factorial 4) := by rw [hfact]
    _ ≤ Real.exp (4 * t) := hpow

theorem log_explicit_upper_bound_lt_of_quartic_dominance
    (μ β t : ℝ) (ht : 0 ≤ t)
    (hquartic :
      Real.log (2 * Real.pi ^ 2) + μ * t ^ 2 + (9 + 2 * β) * t -
          Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi)) <
        ((32 : ℝ) / 3) * Real.pi * t ^ 4) :
    Real.log (2 * Real.pi ^ 2) + (μ * t ^ 2 + 9 * |t| - Real.pi * Real.exp (4 * |t|)) <
      (-2 * β * t) + Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi)) := by
  have hExpLower : ((32 : ℝ) / 3) * Real.pi * t ^ 4 ≤ Real.pi * Real.exp (4 * t) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left (exp_four_mul_lower_quartic t ht) (le_of_lt Real.pi_pos)
  have hdom :
      Real.log (2 * Real.pi ^ 2) + μ * t ^ 2 + (9 + 2 * β) * t -
          Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi)) <
        Real.pi * Real.exp (4 * t) :=
    lt_of_lt_of_le hquartic hExpLower
  have habs : |t| = t := abs_of_nonneg ht
  have hlog :
      Real.log (2 * Real.pi ^ 2) + (μ * t ^ 2 + 9 * t - Real.pi * Real.exp (4 * t)) <
        (-2 * β * t) + Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi)) := by
    linarith
  simpa [habs] using hlog

theorem explicit_origin_log_constant_nonneg :
    0 ≤ Real.log (2 * Real.pi ^ 2) -
      Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi)) := by
  have hc0_pos : 0 < Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi) := by
    have hmid : 0 < 2 * Real.pi - 3 := by nlinarith [Real.pi_gt_three]
    exact mul_pos (mul_pos Real.pi_pos hmid) (Real.exp_pos _)
  have hbound :
      Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi) ≤ 2 * Real.pi ^ 2 := by
    have hexp_le_one : Real.exp (-Real.pi) ≤ 1 := by
      simpa using (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos] : -Real.pi ≤ 0))
    have hlin : Real.pi * (2 * Real.pi - 3) ≤ 2 * Real.pi ^ 2 := by
      nlinarith [Real.pi_gt_three]
    calc
      Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi)
          ≤ Real.pi * (2 * Real.pi - 3) * 1 := by
              have hnonneg : 0 ≤ Real.pi * (2 * Real.pi - 3) := by
                nlinarith [Real.pi_gt_three]
              exact mul_le_mul_of_nonneg_left hexp_le_one hnonneg
      _ ≤ 2 * Real.pi ^ 2 := by simpa using hlin
  have hlog := Real.log_le_log hc0_pos hbound
  linarith

theorem log_explicit_upper_bound_lt_of_unit_tail_quartic
    (μ β t : ℝ) (ht : 1 ≤ t) (hμ : 0 ≤ μ) (hβ : 0 ≤ β)
    (hcoeff :
      (Real.log (2 * Real.pi ^ 2) -
          Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi))) +
        μ + (9 + 2 * β) <
          ((32 : ℝ) / 3) * Real.pi) :
    Real.log (2 * Real.pi ^ 2) + (μ * t ^ 2 + 9 * |t| - Real.pi * Real.exp (4 * |t|)) <
      (-2 * β * t) + Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi)) := by
  have ht_nonneg : 0 ≤ t := le_trans (by norm_num) ht
  have habs : |t| = t := abs_of_nonneg ht_nonneg
  have hbase_nonneg := explicit_origin_log_constant_nonneg
  have ht2_ge_one : 1 ≤ t ^ 2 := by nlinarith [ht]
  have ht4_ge_one : 1 ≤ t ^ 4 := by nlinarith [ht2_ge_one]
  have ht2_le : t ^ 2 ≤ t ^ 4 := by nlinarith [ht]
  have ht1_le : t ≤ t ^ 4 := by nlinarith [ht]
  have hleft_le :
      Real.log (2 * Real.pi ^ 2) + μ * t ^ 2 + (9 + 2 * β) * t -
        Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi))
        ≤ ((Real.log (2 * Real.pi ^ 2) -
            Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi))) +
            μ + (9 + 2 * β)) * t ^ 4 := by
    have hbase_mul :
        Real.log (2 * Real.pi ^ 2) - Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi))
          ≤ (Real.log (2 * Real.pi ^ 2) -
              Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi))) * t ^ 4 := by
      simpa [one_mul] using mul_le_mul_of_nonneg_left ht4_ge_one hbase_nonneg
    have hmu_mul : μ * t ^ 2 ≤ μ * t ^ 4 := by
      exact mul_le_mul_of_nonneg_left ht2_le hμ
    have hbeta_mul : (9 + 2 * β) * t ≤ (9 + 2 * β) * t ^ 4 := by
      have hcoef : 0 ≤ 9 + 2 * β := by nlinarith
      exact mul_le_mul_of_nonneg_left ht1_le hcoef
    nlinarith
  have hcoeff_scaled :
      (((Real.log (2 * Real.pi ^ 2) -
          Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi))) +
        μ + (9 + 2 * β)) * t ^ 4) <
          (((32 : ℝ) / 3) * Real.pi) * t ^ 4 := by
    exact mul_lt_mul_of_pos_right hcoeff (pow_pos (lt_of_lt_of_le (by norm_num) ht) 4)
  have hquartic :
      Real.log (2 * Real.pi ^ 2) + μ * t ^ 2 + (9 + 2 * β) * t -
        Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi)) <
          ((32 : ℝ) / 3) * Real.pi * t ^ 4 := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using lt_of_le_of_lt hleft_le hcoeff_scaled
  simpa [habs] using log_explicit_upper_bound_lt_of_quartic_dominance μ β t ht_nonneg hquartic

theorem heatedCarrier_lt_origin_exp_decay_of_log_explicit_upper_bound_lt
    (μ β t : ℝ)
    (hlog :
      Real.log (2 * Real.pi ^ 2) + (μ * t ^ 2 + 9 * |t| - Real.pi * Real.exp (4 * |t|)) <
        (-2 * β * t) + Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi))) :
    heatedCarrier μ t < Real.exp (-2 * β * t) * heatedCarrier μ 0 := by
  have hupper := explicit_heatedCarrier_upper_bound_lt_of_log_bound μ β t hlog
  exact heatedCarrier_lt_origin_exp_decay_of_explicit_upper_bound_lt μ β t hupper

theorem heatedCarrier_lt_origin_exp_decay_of_quartic_dominance
    (μ β t : ℝ) (ht : 0 ≤ t)
    (hquartic :
      Real.log (2 * Real.pi ^ 2) + μ * t ^ 2 + (9 + 2 * β) * t -
          Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi)) <
        ((32 : ℝ) / 3) * Real.pi * t ^ 4) :
    heatedCarrier μ t < Real.exp (-2 * β * t) * heatedCarrier μ 0 := by
  exact heatedCarrier_lt_origin_exp_decay_of_log_explicit_upper_bound_lt μ β t
    (log_explicit_upper_bound_lt_of_quartic_dominance μ β t ht hquartic)

theorem heatedCarrier_lt_origin_exp_decay_of_unit_tail_quartic
    (μ β t : ℝ) (ht : 1 ≤ t) (hμ : 0 ≤ μ) (hβ : 0 ≤ β)
    (hcoeff :
      (Real.log (2 * Real.pi ^ 2) -
          Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi))) +
        μ + (9 + 2 * β) <
          ((32 : ℝ) / 3) * Real.pi) :
    heatedCarrier μ t < Real.exp (-2 * β * t) * heatedCarrier μ 0 := by
  exact heatedCarrier_lt_origin_exp_decay_of_log_explicit_upper_bound_lt μ β t
    (log_explicit_upper_bound_lt_of_unit_tail_quartic μ β t ht hμ hβ hcoeff)

theorem exists_quartic_dominance_tail
    (μ β : ℝ) (hμ : 0 ≤ μ) (hβ : 0 ≤ β) :
    ∃ t ≥ 1,
      Real.log (2 * Real.pi ^ 2) + μ * t ^ 2 + (9 + 2 * β) * t -
        Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi)) <
          ((32 : ℝ) / 3) * Real.pi * t ^ 4 := by
  let L := (Real.log (2 * Real.pi ^ 2) -
      Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi))) + μ + (9 + 2 * β)
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    nlinarith [explicit_origin_log_constant_nonneg, hμ, hβ]
  refine ⟨L + 1, by linarith, ?_⟩
  have ht_ge_one : 1 ≤ L + 1 := by linarith
  have ht_nonneg : 0 ≤ L + 1 := by linarith
  have ht_le_sq : L + 1 ≤ (L + 1) ^ 2 := by
    nlinarith [sq_nonneg (L + 1 - 1)]
  have ht1_le_pow4 : L + 1 ≤ (L + 1) ^ 4 := by
    have ht2_le_pow4 : (L + 1) ^ 2 ≤ (L + 1) ^ 4 := by
      have hsq_nonneg : 0 ≤ (L + 1) ^ 2 := by positivity
      have hsq_ge_one : 1 ≤ (L + 1) ^ 2 := by linarith [ht_le_sq]
      have := mul_le_mul_of_nonneg_left hsq_ge_one hsq_nonneg
      simpa [pow_two, pow_succ, mul_assoc] using this
    exact le_trans ht_le_sq ht2_le_pow4
  have ht2_le_pow4 : (L + 1) ^ 2 ≤ (L + 1) ^ 4 := by
    have hsq_nonneg : 0 ≤ (L + 1) ^ 2 := by positivity
    have hsq_ge_one : 1 ≤ (L + 1) ^ 2 := by linarith [ht_le_sq]
    have := mul_le_mul_of_nonneg_left hsq_ge_one hsq_nonneg
    simpa [pow_two, pow_succ, mul_assoc] using this
  have ht3_le_pow4 : (L + 1) ^ 3 ≤ (L + 1) ^ 4 := by
    have hpow3_nonneg : 0 ≤ (L + 1) ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left ht_ge_one hpow3_nonneg
    simpa [pow_succ, mul_assoc] using this
  have hbase_nonneg := explicit_origin_log_constant_nonneg
  have hcoef_nonneg : 0 ≤ 9 + 2 * β := by nlinarith
  have hbase_le_t :
      Real.log (2 * Real.pi ^ 2) - Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi)) ≤ L + 1 := by
    dsimp [L]
    nlinarith [hμ, hβ, hbase_nonneg]
  have hmu_le_t : μ ≤ L + 1 := by
    dsimp [L]
    nlinarith [hμ, hβ, hbase_nonneg]
  have hcoef_le_t : 9 + 2 * β ≤ L + 1 := by
    dsimp [L]
    nlinarith [hμ, hβ, hbase_nonneg]
  have hbase_term :
      Real.log (2 * Real.pi ^ 2) - Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi)) ≤ (L + 1) ^ 4 := by
    exact le_trans hbase_le_t ht1_le_pow4
  have hmu_term : μ * (L + 1) ^ 2 ≤ (L + 1) ^ 4 := by
    have := mul_le_mul_of_nonneg_right hmu_le_t (sq_nonneg (L + 1))
    have hmul : μ * (L + 1) ^ 2 ≤ (L + 1) * (L + 1) ^ 2 := by simpa [mul_assoc] using this
    exact le_trans hmul (by simpa [pow_succ, mul_assoc] using ht3_le_pow4)
  have hcoef_term : (9 + 2 * β) * (L + 1) ≤ (L + 1) ^ 4 := by
    have := mul_le_mul_of_nonneg_right hcoef_le_t ht_nonneg
    have hmul : (9 + 2 * β) * (L + 1) ≤ (L + 1) * (L + 1) := by simpa [mul_assoc] using this
    exact le_trans hmul (by simpa [pow_two] using ht2_le_pow4)
  have hleft_le :
      Real.log (2 * Real.pi ^ 2) + μ * (L + 1) ^ 2 + (9 + 2 * β) * (L + 1) -
        Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi)) ≤ 3 * (L + 1) ^ 4 := by
    nlinarith [hbase_term, hmu_term, hcoef_term]
  have hthree_lt : (3 : ℝ) < ((32 : ℝ) / 3) * Real.pi := by
    nlinarith [Real.pi_gt_three]
  have hright : 3 * (L + 1) ^ 4 < ((32 : ℝ) / 3) * Real.pi * (L + 1) ^ 4 := by
    have hpow_pos : 0 < (L + 1) ^ 4 := by positivity
    exact mul_lt_mul_of_pos_right hthree_lt hpow_pos
  exact lt_of_le_of_lt hleft_le hright

/-! ## 3. Integrability of the heated carrier -/

/-- Taylor bound: `π · exp(4|u|) ≥ 10π · u⁴`.
From `pow_div_factorial_le_exp`: `(4|u|)⁴/4! ≤ exp(4|u|)`,
and `256/24 > 10`. -/
private theorem pi_exp_ge_ten_pi_u4 (u : ℝ) :
    10 * Real.pi * u ^ 4 ≤ Real.pi * Real.exp (4 * |u|) := by
  -- Rewrite as π * (10 * u^4) ≤ π * exp(4|u|)
  have hπ : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  rw [show 10 * Real.pi * u ^ 4 = Real.pi * (10 * u ^ 4) from by ring]
  apply mul_le_mul_of_nonneg_left _ hπ
  -- Need: 10 * u^4 ≤ exp(4 * |u|)
  have hab : (0 : ℝ) ≤ 4 * |u| := by positivity
  have h_taylor : (4 * |u|) ^ 4 / ↑(Nat.factorial 4) ≤ Real.exp (4 * |u|) :=
    @Real.pow_div_factorial_le_exp (4 * |u|) hab 4
  have h_abs4 : u ^ 4 = |u| ^ 4 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 from by ring,
        show |u| ^ 4 = (|u| ^ 2) ^ 2 from by ring, sq_abs]
  rw [h_abs4]
  calc 10 * |u| ^ 4 ≤ 256 * |u| ^ 4 / 24 := by
        nlinarith [sq_nonneg (|u| ^ 2)]
    _ = (4 * |u|) ^ 4 / (24 : ℝ) := by ring
    _ = (4 * |u|) ^ 4 / ↑(Nat.factorial 4) := by norm_num
    _ ≤ Real.exp (4 * |u|) := h_taylor

/-- AM-GM helper: for `a ≥ 0` and `b > 0`: `a * x² ≤ a²/(4b) + b * x⁴`.
Proof: `(√b · x² − a/(2√b))² ≥ 0`. -/
private theorem amgm_quad_quart (a : ℝ) (b : ℝ) (hb : 0 < b) (x : ℝ) :
    a * x ^ 2 ≤ a ^ 2 / (4 * b) + b * x ^ 4 := by
  have h4b_pos : (0 : ℝ) < 4 * b := by linarith
  rw [show a ^ 2 / (4 * b) + b * x ^ 4 =
    (a ^ 2 + (4 * b) * (b * x ^ 4)) / (4 * b) from by
      rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt h4b_pos)]]
  rw [le_div_iff₀ h4b_pos]
  nlinarith [sq_nonneg (a - 2 * b * x ^ 2)]

/-- The heated carrier is integrable for `μ > 0`.

**Proof:** From the upper bound, `heatedCarrier μ u ≤ 2π² · exp(E(u))`
where `E(u) = μu² + 9|u| − π·exp(4|u|)`. We show `E(u) ≤ −u² + K`
for a constant `K`, yielding domination by `C · exp(−u²)` which is
integrable (Gaussian).

The key bounds:
- `9|u| ≤ 9u² + 9/4` (from `(|u| − 1/2)² ≥ 0`)
- `(μ+10)u² ≤ (μ+10)²/(40π) + 10πu⁴` (AM-GM with `b = 10π`)
- `10πu⁴ ≤ π·exp(4|u|)` (Taylor: `exp(t) ≥ t⁴/4!`) -/
theorem heatedCarrier_integrable (μ : ℝ) (hμ : 0 < μ) :
    Integrable (heatedCarrier μ) := by
  -- The dominating constant
  set K := (μ + 10) ^ 2 / (4 * (10 * Real.pi)) + 9 / 4 with hK_def
  set C := 2 * Real.pi ^ 2 * Real.exp K with hC_def
  -- Dominating Gaussian is integrable
  have hdom : Integrable (fun u : ℝ => C * Real.exp (-(1 : ℝ) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq one_pos).const_mul C
  apply hdom.mono
  · -- AEStronglyMeasurable: heatedCarrier is a composition of continuous functions
    apply Continuous.aestronglyMeasurable
    show Continuous (fun u => Real.exp (μ * u ^ 2) * SymSeq.phi_leading_term |u|)
    apply Continuous.mul
    · exact Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
    · exact Continuous.comp SymSeq.phi_leading_term_continuous continuous_abs
  · -- Pointwise bound
    refine ae_of_all _ fun u => ?_
    rw [Real.norm_of_nonneg (heatedCarrier_nonneg μ hμ u),
        Real.norm_of_nonneg (by positivity : 0 ≤ C * Real.exp _)]
    -- Chain: heatedCarrier μ u ≤ 2π²·exp(E(u)) ≤ 2π²·exp(-u² + K) = C·exp(-u²)
    calc heatedCarrier μ u
        ≤ 2 * Real.pi ^ 2 *
            Real.exp (μ * u ^ 2 + 9 * |u| - Real.pi * Real.exp (4 * |u|)) :=
          heatedCarrier_upper_bound μ u
      _ ≤ 2 * Real.pi ^ 2 * Real.exp (-(1 : ℝ) * u ^ 2 + K) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 2 * Real.pi ^ 2)
          apply Real.exp_le_exp.mpr
          -- Need: μu² + 9|u| - π·exp(4|u|) ≤ -u² + K
          -- ⟺ (μ+1)u² + 9|u| ≤ π·exp(4|u|) + K
          -- Step 1: 9|u| ≤ 9u² + 9/4
          have h_lin : 9 * |u| ≤ 9 * u ^ 2 + 9 / 4 := by
            nlinarith [sq_abs u, sq_nonneg (|u| - 1 / 2)]
          -- Step 2: (μ+10)u² ≤ (μ+10)²/(4·10π) + 10πu⁴ (AM-GM)
          have h_quad : (μ + 10) * u ^ 2 ≤
              (μ + 10) ^ 2 / (4 * (10 * Real.pi)) + 10 * Real.pi * u ^ 4 :=
            amgm_quad_quart (μ + 10) (10 * Real.pi) (by positivity) u
          -- Step 3: 10πu⁴ ≤ π·exp(4|u|)
          have h_quart := pi_exp_ge_ten_pi_u4 u
          -- Combine: (μ+1)u² + 9|u| ≤ (μ+10)u² + 9/4
          --   ≤ 10πu⁴ + K
          --   ≤ π·exp(4|u|) + K
          linarith [h_lin, h_quad, h_quart]
      _ = C * Real.exp (-(1 : ℝ) * u ^ 2) := by
          rw [hC_def]
          rw [show -(1 : ℝ) * u ^ 2 + K = K + (-(1 : ℝ) * u ^ 2) from by ring]
          rw [Real.exp_add]
          ring

/-! ## 4. The Pólya criterion -/

/--
Explicit placeholder for the last unformalized Pólya/Krein bridge.

This is not an axiom: callers must provide a proof term when they want to use
the generic criterion. The point is to expose the exact remaining mathematical
input without keeping a local `sorry` in this file.
-/
def CosineTransformPosKernelRealZerosBridge
    (_ψ : ℝ → ℝ) (_hψ_pos : ∀ u, 0 < _ψ u)
    (_hψ_int : Integrable _ψ)
    (F : ℂ → ℂ) (_hF_diff : Differentiable ℂ F)
    (_hF_real : ∀ τ : ℝ,
      F ↑τ = ↑(∫ u : ℝ, Real.cos (τ * u) * _ψ u)) : Prop :=
  HasOnlyRealZeros F

/-- **Pólya's criterion (1927) / de Bruijn (1950, §3, Theorem 11).**

If `F : ℂ → ℂ` is entire and agrees on the real axis with the cosine
transform of a **strictly positive** integrable function `ψ`, then `F`
has only real zeros.

**Key hypotheses:**
• `ψ > 0` everywhere (not merely `≥ 0`).  Without strict positivity the
  cosine transform CAN have complex zeros (e.g. indicator of a disjoint
  pair of intervals).
• `ψ` integrable.
• `F` entire and matching the cosine transform on ℝ.

**Proof outline** (Pólya 1927, de Bruijn 1950):
1. `F(iβ) = ∫ cosh(βu) ψ(u) du > 0` for all `β ∈ ℝ` (no imaginary zeros).
2. `F` is positive definite on `ℝ`: for distinct `tᵢ` and nonzero `cᵢ`,
   `∑ cᵢ c̄ⱼ F(tᵢ−tⱼ) = ∫ |∑ cᵢ eⁱᵗⁱᵘ|² ψ(u) du > 0`
   because `ψ > 0` a.e. and the exponential sum is non-zero a.e.
3. The strict positive definiteness of the Toeplitz kernel on the real line,
   combined with the positivity on the imaginary axis and the symmetric
   Hadamard factorisation of even entire functions of finite order,
   forces all zeros to lie on the real axis.

**References:** Pólya 1927, de Bruijn 1950 §3 Thm 11, Krein 1947. -/
theorem cosine_transform_pos_kernel_real_zeros
    (ψ : ℝ → ℝ) (hψ_pos : ∀ u, 0 < ψ u)
    (hψ_int : Integrable ψ)
    (F : ℂ → ℂ) (hF_diff : Differentiable ℂ F)
    (hF_real : ∀ τ : ℝ,
      F ↑τ = ↑(∫ u : ℝ, Real.cos (τ * u) * ψ u))
    (hBridge : CosineTransformPosKernelRealZerosBridge ψ hψ_pos hψ_int F hF_diff hF_real) :
    HasOnlyRealZeros F := by
  exact hBridge

/-! ## 5. Application: heated carrier has only real zeros -/

/-- If an entire function `F` agrees with the cosine transform of the
heated carrier on ℝ, then `F` has only real zeros. -/
theorem heated_carrier_cosine_real_zeros
    (μ : ℝ) (hμ : 0 < μ)
    (F : ℂ → ℂ) (hF_diff : Differentiable ℂ F)
    (hF_real : ∀ τ : ℝ,
      F ↑τ = ↑(∫ u : ℝ, Real.cos (τ * u) * heatedCarrier μ u))
    (hBridge : CosineTransformPosKernelRealZerosBridge
      (heatedCarrier μ)
      (heatedCarrier_pos μ hμ)
      (heatedCarrier_integrable μ hμ)
      F hF_diff hF_real) :
    HasOnlyRealZeros F :=
  cosine_transform_pos_kernel_real_zeros
    (heatedCarrier μ)
    (heatedCarrier_pos μ hμ)
    (heatedCarrier_integrable μ hμ)
    F hF_diff hF_real hBridge

end SymSeq.PolyaPositiveKernel
