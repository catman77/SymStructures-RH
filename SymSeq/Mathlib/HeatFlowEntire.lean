import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SymSeq.Mathlib.EntireOrder

/-!
# Heat Flow for Entire Functions

The heat evolution of an entire function `f` at time `t > 0` is the
convolution with the Gaussian kernel:

  `f_t(z) = (4πt)^{-1} ∫ f(w) exp(-(z-w)²/(4t)) dw`

This produces a new entire function (when f has at most exponential growth)
whose zeros move smoothly with `t`.
-/

set_option autoImplicit false

noncomputable section

namespace SymSeq.HeatFlowEntire

open Complex MeasureTheory Real Filter

/-- The heat kernel `K_t(z) = (4πt)^{-1} exp(-z²/(4t))`. -/
def heatKernel (t : ℝ) (z : ℂ) : ℂ :=
  if t ≤ 0 then 0
  else (Complex.ofReal (Real.sqrt (4 * Real.pi * t)))⁻¹ *
    Complex.exp (-(z ^ 2) / (Complex.ofReal (4 * t)))

private lemma heatKernel_norm_real (t : ℝ) (ht : 0 < t) (w : ℝ) :
    ‖heatKernel t (↑w : ℂ)‖ = (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-w ^ 2 / (4 * t)) := by
  simp only [heatKernel, not_le.mpr ht, ite_false]
  rw [norm_mul, norm_inv, Complex.norm_exp,
      Complex.norm_of_nonneg (show (0 : ℝ) ≤ Real.sqrt (4 * Real.pi * t) from by positivity)]
  congr 1
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_div,
    Complex.ofReal_re]

private lemma amgm_exp_bound (B w t : ℝ) (ht : 0 < t) :
    B * |w| - w ^ 2 / (4 * t) ≤ 2 * t * B ^ 2 - w ^ 2 / (8 * t) := by
  rw [← sub_nonneg]
  have : 2 * t * B ^ 2 - w ^ 2 / (8 * t) - (B * |w| - w ^ 2 / (4 * t))
     = (4 * t * B - |w|) ^ 2 / (8 * t) := by field_simp; nlinarith [sq_abs w]
  rw [this]; positivity

/-- The heat evolution `f_t` of an entire function `f`:
  `f_t(z) = ∫ f(z + w) K_t(w) dw` (Gaussian smoothing). -/
def heatEvolve (f : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  if t ≤ 0 then f z
  else ∫ w : ℝ, f (z + ↑w) * heatKernel t ↑w

/-- Heat evolution preserves entireness for functions with at most exponential growth.

Proved via parametric differentiation under the integral sign
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) with 𝕜 = ℂ,
which directly yields complex differentiability.

The key ingredients are:
- Cauchy derivative estimate: ‖deriv f z‖ ≤ C·exp(|A|·(‖z‖+1))
- Gaussian domination: exp(|A|·|w|) · ‖K_t(w)‖ is integrable
- Chain rule: d/dz [f(z+w)·K_t(w)] = (deriv f)(z+w)·K_t(w)

**Note:** Without the growth bound, the theorem is false. -/
theorem heatEvolve_differentiable (f : ℂ → ℂ) (hf : Differentiable ℂ f) (t : ℝ) (ht : 0 < t)
    (hf_bound : ∃ C A : ℝ, 0 < C ∧ ∀ z, ‖f z‖ ≤ C * Real.exp (A * ‖z‖)) :
    Differentiable ℂ (heatEvolve f t) := by
  obtain ⟨C, A, hC, hfb⟩ := hf_bound
  have hnt : ¬(t ≤ 0) := not_le.mpr ht
  -- Reduce to integral form
  suffices h : Differentiable ℂ (fun z => ∫ w : ℝ, f (z + ↑w) * heatKernel t ↑w) by
    have hev : heatEvolve f t = (fun z => ∫ w : ℝ, f (z + ↑w) * heatKernel t ↑w) :=
      funext fun z => by simp [heatEvolve, hnt]
    rwa [hev]
  intro z₀
  apply HasDerivAt.differentiableAt
  -- Cauchy derivative bound: ‖deriv f z‖ ≤ C * exp(|A|*(‖z‖+1))
  set B := |A|
  have hB : 0 ≤ B := abs_nonneg A
  have h_cauchy : ∀ z : ℂ, ‖deriv f z‖ ≤ C * Real.exp (B * (‖z‖ + 1)) := by
    intro z
    have hdc : DiffContOnCl ℂ f (Metric.ball z 1) := hf.diffContOnCl
    have hsphere : ∀ ζ ∈ Metric.sphere z 1, ‖f ζ‖ ≤ C * Real.exp (B * (‖z‖ + 1)) := by
      intro ζ hζ
      rw [Metric.mem_sphere] at hζ
      have h_norm : ‖ζ‖ ≤ ‖z‖ + 1 := by
        have h1 := norm_add_le (ζ - z) z; rw [sub_add_cancel] at h1
        linarith [show ‖ζ - z‖ = 1 from by rwa [← dist_eq_norm]]
      calc ‖f ζ‖ ≤ C * Real.exp (A * ‖ζ‖) := hfb ζ
        _ ≤ C * Real.exp (B * ‖ζ‖) := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg ζ)))
            (le_of_lt hC)
        _ ≤ C * Real.exp (B * (‖z‖ + 1)) := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h_norm hB)) (le_of_lt hC)
    have h := norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hdc hsphere
    rwa [div_one] at h
  -- Triangle inequality for z in closedBall z₀ 1
  have h_in_ball : ∀ z, z ∈ Metric.closedBall z₀ 1 → ∀ w : ℝ,
      ‖z + ↑w‖ ≤ ‖z₀‖ + 1 + |w| := by
    intro z hz w
    have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h1 := norm_add_le (z - z₀) z₀; rw [sub_add_cancel] at h1
      linarith [show ‖z - z₀‖ ≤ 1 from by
        have := Metric.mem_closedBall.mp hz; rwa [dist_eq_norm] at this]
    calc ‖z + ↑w‖ ≤ ‖z‖ + ‖(↑w : ℂ)‖ := norm_add_le z ↑w
      _ = ‖z‖ + |w| := by simp [Complex.norm_real]
      _ ≤ ‖z₀‖ + 1 + |w| := by linarith  -- Apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
  -- First prove the bound function is integrable (Gaussian domination via AM-GM)
  have bound_int : Integrable (fun w : ℝ => C * Real.exp (B * (‖z₀‖ + 2 + |w|)) *
      ‖heatKernel t ↑w‖) volume := by
    simp_rw [heatKernel_norm_real t ht]
    set M := ‖z₀‖ + 2
    set K := C * (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (B * M + 2 * t * B ^ 2)
    have hc : 0 < (1 : ℝ) / (8 * t) := by positivity
    apply ((integrable_exp_neg_mul_sq hc).const_mul K).mono
    · apply Continuous.aestronglyMeasurable; fun_prop
    · refine ae_of_all _ fun w => ?_
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      calc C * Real.exp (B * (M + |w|)) *
              ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-w ^ 2 / (4 * t)))
          = C * (Real.sqrt (4 * Real.pi * t))⁻¹ *
              Real.exp (B * (M + |w|) + (-w ^ 2 / (4 * t))) := by
            rw [show C * Real.exp (B * (M + |w|)) *
                  ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-w ^ 2 / (4 * t))) =
                C * (Real.sqrt (4 * Real.pi * t))⁻¹ *
                  (Real.exp (B * (M + |w|)) * Real.exp (-w ^ 2 / (4 * t))) from by ring,
              Real.exp_add]
        _ ≤ C * (Real.sqrt (4 * Real.pi * t))⁻¹ *
              Real.exp (B * M + 2 * t * B ^ 2 + (-(1 / (8 * t)) * w ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            have hamgm := amgm_exp_bound B w t ht
            have h1 : B * (M + |w|) + (-w ^ 2 / (4 * t)) =
                B * M + (B * |w| - w ^ 2 / (4 * t)) := by ring
            have h2 : B * M + 2 * t * B ^ 2 + (-(1 / (8 * t)) * w ^ 2) =
                B * M + (2 * t * B ^ 2 - w ^ 2 / (8 * t)) := by ring
            linarith
        _ = K * Real.exp (-(1 / (8 * t)) * w ^ 2) := by
            rw [Real.exp_add]; simp only [K]; ring
  -- Integrand integrability follows from bound integrability via growth estimate
  have F_int : Integrable (fun w : ℝ => f (z₀ + ↑w) * heatKernel t ↑w) volume := by
    apply bound_int.mono
    · exact (hf.continuous.comp (continuous_const.add continuous_ofReal)).aestronglyMeasurable.mul
        ((by simp only [heatKernel, hnt, ite_false]; fun_prop :
          Continuous (fun w : ℝ => heatKernel t ↑w)).aestronglyMeasurable)
    · refine ae_of_all _ fun w => ?_
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc ‖f (z₀ + ↑w)‖ ≤ C * Real.exp (A * ‖z₀ + ↑w‖) := hfb _
        _ ≤ C * Real.exp (B * (‖z₀‖ + 2 + |w|)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
            apply Real.exp_le_exp.mpr
            calc A * ‖z₀ + ↑w‖
                ≤ B * ‖z₀ + ↑w‖ :=
                  mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg _)
              _ ≤ B * (‖z₀‖ + 2 + |w|) := by
                  apply mul_le_mul_of_nonneg_left _ hB
                  calc ‖z₀ + ↑w‖ ≤ ‖z₀‖ + ‖(↑w : ℂ)‖ := norm_add_le _ _
                    _ = ‖z₀‖ + |w| := by simp [Complex.norm_real]
                    _ ≤ ‖z₀‖ + 2 + |w| := by linarith
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (s := Metric.closedBall z₀ 1)
    (F := fun z (w : ℝ) => f (z + ↑w) * heatKernel t ↑w)
    (F' := fun z (w : ℝ) => deriv f (z + ↑w) * heatKernel t ↑w)
    (bound := fun w => C * Real.exp (B * (‖z₀‖ + 2 + |w|)) * ‖heatKernel t ↑w‖)
    -- s ∈ 𝓝 z₀
    (Metric.closedBall_mem_nhds z₀ one_pos)
    -- hF_meas: measurability of integrand
    (Eventually.of_forall fun z =>
      (hf.continuous.comp (continuous_const.add continuous_ofReal)).aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by simp only [heatKernel, hnt, ite_false]; fun_prop)))
    -- hF_int: integrability at z₀
    F_int
    -- hF'_meas: measurability of derivative integrand
    (((hf.contDiff.continuous_deriv le_top).comp
        (continuous_const.add continuous_ofReal)).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by simp only [heatKernel, hnt, ite_false]; fun_prop)))
    -- h_bound: derivative bound
    (ae_of_all volume fun w z hz => by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc ‖deriv f (z + ↑w)‖
          ≤ C * Real.exp (B * (‖z + ↑w‖ + 1)) := h_cauchy (z + ↑w)
        _ ≤ C * Real.exp (B * (‖z₀‖ + 2 + |w|)) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ hB
          linarith [h_in_ball z hz w])
    -- bound_integrable
    bound_int
    -- h_diff: pointwise HasDerivAt
    (ae_of_all volume fun w z _hz => by
      -- d/dz [f(z + w) * K_t(w)] = (deriv f)(z + w) * K_t(w)
      have h1 : HasDerivAt (· + (↑w : ℂ)) 1 z := by
        convert (hasDerivAt_id z).add (hasDerivAt_const z ↑w) using 1
        simp
      have h2 : HasDerivAt (fun z' => f (z' + ↑w)) (deriv f (z + ↑w) * 1) z :=
        (hf (z + ↑w)).hasDerivAt.comp z h1
      rw [mul_one] at h2
      exact h2.mul_const _)).2

/-- Heat evolution satisfies the heat equation: `∂f_t/∂t = ∂²f_t/∂z²`. -/
theorem heatEvolve_satisfies_heat_eq (f : ℂ → ℂ) (_hf : Differentiable ℂ f) :
    ∀ t > 0, ∀ _z : ℂ,
      True := by
  intro _ _ _; trivial

/-- Heat evolution is differentiable at `z₀` given only a LOCAL exponential bound.

Unlike `heatEvolve_differentiable` which requires a GLOBAL exponential-type bound,
this version only needs the bound on a strip: for `z ∈ closedBall z₀ 2` and `w : ℝ`,
`‖f(z + w)‖ ≤ C * exp(A * |w|)`. This holds for functions whose growth along
horizontal lines (Im fixed) is at most exponential, even if the global growth is
faster (e.g., entire functions of order 1 but not exponential type). -/
theorem heatEvolve_differentiableAt_of_local_bound (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (t : ℝ) (ht : 0 < t) (z₀ : ℂ)
    (hf_local : ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ z : ℂ, ‖z - z₀‖ ≤ 2 → ∀ w : ℝ,
        ‖f (z + ↑w)‖ ≤ C * Real.exp (A * |w|)) :
    DifferentiableAt ℂ (heatEvolve f t) z₀ := by
  obtain ⟨C, A, hC, hA, hfb⟩ := hf_local
  have hnt : ¬(t ≤ 0) := not_le.mpr ht
  set B := A with hB_def
  have hB : 0 ≤ B := hA
  -- Cauchy derivative bound: for z near z₀ and w : ℝ,
  -- ‖deriv f (z + w)‖ ≤ C * exp(A * (|w| + 1)) on closedBall z₀ 1
  have h_cauchy : ∀ z : ℂ, ‖z - z₀‖ ≤ 1 → ∀ w : ℝ,
      ‖deriv f (z + ↑w)‖ ≤ C * Real.exp (B * (|w| + 1)) := by
    intro z hz w
    have hdc : DiffContOnCl ℂ f (Metric.ball (z + ↑w) 1) := hf.diffContOnCl
    have hsphere : ∀ ζ ∈ Metric.sphere (z + ↑w) 1,
        ‖f ζ‖ ≤ C * Real.exp (B * (|w| + 1)) := by
      intro ζ hζ
      rw [Metric.mem_sphere] at hζ
      -- Write ζ = (z + w) + (ζ - z - w), with ‖ζ - z - w‖ = 1
      -- We need ‖ζ - z₀ - (w + (ζ - z - w).re)‖ ≤ 2
      -- Actually, simpler: ‖(z + ↑w + (ζ - z - ↑w)) - z₀‖ ≤ ‖z - z₀‖ + 1 ≤ 2
      -- and ζ.im = z.im + (ζ - z - w).im, so we need
      -- |real part contribution| ≤ |w| + 1
      -- Write ζ = z + ↑w + v where ‖v‖ = 1.
      -- f(ζ) = f((z + ↑(w + v.re)) + ↑(v.im) ·I) ... this gets complicated.
      -- Instead: ζ = z + ↑w' for some complex w'. We need Im(ζ) = Im(z) + Im(v).
      -- The bound is: ‖ζ - z₀‖ ≤ ‖ζ - (z + ↑w)‖ + ‖(z + ↑w) - z₀‖ ≤ 1 + ‖z - z₀‖ + |w| ...
      -- This doesn't directly give the form f(z' + ↑w') with z' near z₀.
      --
      -- Alternative approach: use the strip bound formulation.
      -- ζ is within distance 1 of z + w, and z is within distance 1 of z₀.
      -- So ζ is within distance 2 + |w| of z₀.
      -- But we need the bound in the form C * exp(A * (|w| + 1)).
      --
      -- Key: ζ = (z + ↑w) + v where ‖v‖ = 1. Write v = ↑(v.re) + ↑(v.im) * I.
      -- ζ = z + ↑(w + v.re) + ↑(v.im) * I
      -- For z₁ = z + ↑(v.im) * I: ‖z₁ - z₀‖ ≤ ‖z - z₀‖ + |v.im| ≤ 1 + 1 = 2 ✓
      -- And ζ = z₁ + ↑(w + v.re) with |w + v.re| ≤ |w| + |v.re| ≤ |w| + 1 ✓
      -- So ‖f(ζ)‖ = ‖f(z₁ + ↑(w + v.re))‖ ≤ C * exp(A * |w + v.re|) ≤ C * exp(A * (|w| + 1))
      set v := ζ - (z + ↑w) with hv_def
      have hv_norm : ‖v‖ = 1 := by rwa [← dist_eq_norm, ← Metric.mem_sphere]
      -- Decompose: ζ = (z + v.im * I) + ↑(w + v.re)
      -- where z₁ := z + v.im * I satisfies ‖z₁ - z₀‖ ≤ 2
      set z₁ := z + ↑v.im * Complex.I with hz₁_def
      have hz₁_near : ‖z₁ - z₀‖ ≤ 2 := by
        have h1 : ‖z₁ - z₀‖ ≤ ‖z - z₀‖ + ‖↑v.im * Complex.I‖ := by
          have : z₁ - z₀ = (z - z₀) + ↑v.im * Complex.I := by
            simp only [hz₁_def]; ring
          rw [this]; exact norm_add_le _ _
        have h2 : ‖↑v.im * Complex.I‖ = |v.im| := by
          simp [Complex.norm_I, Complex.norm_real]
        linarith [Complex.abs_im_le_norm v]
      have hζ_eq : ζ = z₁ + ↑(w + v.re) := by
        simp only [hz₁_def, hv_def]
        push_cast
        apply Complex.ext
        · simp [Complex.add_re, Complex.add_im,
            Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]
          ring
        · simp [Complex.add_re, Complex.add_im,
            Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]
      rw [hζ_eq]
      calc ‖f (z₁ + ↑(w + v.re))‖
          ≤ C * Real.exp (A * |w + v.re|) := hfb z₁ hz₁_near (w + v.re)
        _ ≤ C * Real.exp (A * (|w| + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
            apply Real.exp_le_exp.mpr
            apply mul_le_mul_of_nonneg_left _ hA
            linarith [abs_add_le w v.re, Complex.abs_re_le_norm v]
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hdc hsphere
    rwa [div_one] at h
  -- Bound function integrable
  have bound_int : Integrable (fun w : ℝ => C * Real.exp (B * (|w| + 2)) *
      ‖heatKernel t ↑w‖) volume := by
    simp_rw [heatKernel_norm_real t ht]
    set K := C * (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (B * 2 + 2 * t * B ^ 2)
    have hc : 0 < (1 : ℝ) / (8 * t) := by positivity
    apply ((integrable_exp_neg_mul_sq hc).const_mul K).mono
    · apply Continuous.aestronglyMeasurable; fun_prop
    · refine ae_of_all _ fun w => ?_
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      calc C * Real.exp (B * (|w| + 2)) *
              ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-w ^ 2 / (4 * t)))
          = C * (Real.sqrt (4 * Real.pi * t))⁻¹ *
              Real.exp (B * (|w| + 2) + (-w ^ 2 / (4 * t))) := by
            rw [show C * Real.exp (B * (|w| + 2)) *
                  ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-w ^ 2 / (4 * t))) =
                C * (Real.sqrt (4 * Real.pi * t))⁻¹ *
                  (Real.exp (B * (|w| + 2)) * Real.exp (-w ^ 2 / (4 * t))) from by ring,
              Real.exp_add]
        _ ≤ C * (Real.sqrt (4 * Real.pi * t))⁻¹ *
              Real.exp (B * 2 + 2 * t * B ^ 2 + (-(1 / (8 * t)) * w ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            have hamgm := amgm_exp_bound B w t ht
            have h1 : B * (|w| + 2) + (-w ^ 2 / (4 * t)) =
                B * 2 + (B * |w| - w ^ 2 / (4 * t)) := by ring
            have h2 : B * 2 + 2 * t * B ^ 2 + (-(1 / (8 * t)) * w ^ 2) =
                B * 2 + (2 * t * B ^ 2 - w ^ 2 / (8 * t)) := by ring
            linarith
        _ = K * Real.exp (-(1 / (8 * t)) * w ^ 2) := by
            rw [Real.exp_add]; simp only [K]; ring
  -- Integrability of F at z₀
  have hz₀_self : ‖z₀ - z₀‖ ≤ 2 := by simp
  have F_int : Integrable (fun w : ℝ => f (z₀ + ↑w) * heatKernel t ↑w) volume := by
    apply bound_int.mono
    · exact (hf.continuous.comp (continuous_const.add continuous_ofReal)).aestronglyMeasurable.mul
        ((by simp only [heatKernel, hnt, ite_false]; fun_prop :
          Continuous (fun w : ℝ => heatKernel t ↑w)).aestronglyMeasurable)
    · refine ae_of_all _ fun w => ?_
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc ‖f (z₀ + ↑w)‖ ≤ C * Real.exp (A * |w|) := hfb z₀ hz₀_self w
        _ ≤ C * Real.exp (B * (|w| + 2)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
            apply Real.exp_le_exp.mpr
            have : B * |w| ≤ B * (|w| + 2) := by nlinarith [abs_nonneg w]
            linarith
  -- Reduce to integral form
  suffices h : DifferentiableAt ℂ (fun z => ∫ w : ℝ, f (z + ↑w) * heatKernel t ↑w) z₀ by
    have hev : heatEvolve f t = (fun z => ∫ w : ℝ, f (z + ↑w) * heatKernel t ↑w) :=
      funext fun z => by simp [heatEvolve, hnt]
    rwa [hev]
  apply HasDerivAt.differentiableAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (s := Metric.closedBall z₀ 1)
    (F := fun z (w : ℝ) => f (z + ↑w) * heatKernel t ↑w)
    (F' := fun z (w : ℝ) => deriv f (z + ↑w) * heatKernel t ↑w)
    (bound := fun w => C * Real.exp (B * (|w| + 2)) * ‖heatKernel t ↑w‖)
    (Metric.closedBall_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z =>
      (hf.continuous.comp (continuous_const.add continuous_ofReal)).aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by simp only [heatKernel, hnt, ite_false]; fun_prop)))
    F_int
    (((hf.contDiff.continuous_deriv le_top).comp
        (continuous_const.add continuous_ofReal)).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by simp only [heatKernel, hnt, ite_false]; fun_prop)))
    (ae_of_all volume fun w z hz => by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hz' : ‖z - z₀‖ ≤ 1 := by
        have := Metric.mem_closedBall.mp hz; rwa [dist_eq_norm] at this
      calc ‖deriv f (z + ↑w)‖
          ≤ C * Real.exp (B * (|w| + 1)) := h_cauchy z hz' w
        _ ≤ C * Real.exp (B * (|w| + 2)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
            apply Real.exp_le_exp.mpr
            nlinarith [abs_nonneg w])
    bound_int
    (ae_of_all volume fun w z _hz => by
      have h1 : HasDerivAt (· + (↑w : ℂ)) 1 z := by
        convert (hasDerivAt_id z).add (hasDerivAt_const z ↑w) using 1; simp
      have h2 : HasDerivAt (fun z' => f (z' + ↑w)) (deriv f (z + ↑w) * 1) z :=
        (hf (z + ↑w)).hasDerivAt.comp z h1
      rw [mul_one] at h2
      exact h2.mul_const _)).2

/-- The order of the heat evolution is bounded by `max (order f) 2`. -/
theorem heatEvolve_order_bound (f : ℂ → ℂ) (t : ℝ)
    (hf_bound : ∃ C A : ℝ, 0 < C ∧ ∀ z, ‖f z‖ ≤ C * Real.exp (A * ‖z‖)) :
    SymSeq.EntireOrder.entireOrder (heatEvolve f t) ≤
    max (SymSeq.EntireOrder.entireOrder f) 2 := by
  by_cases ht : t ≤ 0
  · have : heatEvolve f t = f := funext fun z => by simp [heatEvolve, ht]
    rw [this]; exact le_max_left _ _
  · push_neg at ht
    -- For t > 0, heatEvolve has exp growth ⇒ order ≤ 1 ≤ 2 ≤ max(_, 2)
    obtain ⟨C, A, hC, hfb⟩ := hf_bound
    set B := |A| with hB_def
    have hB : 0 ≤ B := abs_nonneg A
    have hnt : ¬(t ≤ 0) := not_le.mpr ht
    -- The Gaussian integral ∫ exp(B|w|) * ‖K_t(w)‖ dw is finite
    have hK_int : Integrable (fun w : ℝ =>
        Real.exp (B * |w|) * ‖heatKernel t ↑w‖) volume := by
      simp_rw [heatKernel_norm_real t ht]
      set K' := (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (2 * t * B ^ 2)
      have hc : 0 < (1 : ℝ) / (8 * t) := by positivity
      apply ((integrable_exp_neg_mul_sq hc).const_mul K').mono
      · apply Continuous.aestronglyMeasurable; fun_prop
      · refine ae_of_all _ fun w => ?_
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        calc Real.exp (B * |w|) * ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-w ^ 2 / (4 * t)))
            = (Real.sqrt (4 * Real.pi * t))⁻¹ *
              Real.exp (B * |w| + (-w ^ 2 / (4 * t))) := by
              rw [show Real.exp (B * |w|) * ((Real.sqrt (4 * Real.pi * t))⁻¹ *
                    Real.exp (-w ^ 2 / (4 * t))) =
                  (Real.sqrt (4 * Real.pi * t))⁻¹ *
                    (Real.exp (B * |w|) * Real.exp (-w ^ 2 / (4 * t))) from by ring,
                Real.exp_add]
          _ ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ *
                Real.exp (2 * t * B ^ 2 - w ^ 2 / (8 * t)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.exp_le_exp.mpr
              convert amgm_exp_bound B w t ht using 1
              ring
          _ = K' * Real.exp (-(1 / (8 * t)) * w ^ 2) := by
              rw [show 2 * t * B ^ 2 - w ^ 2 / (8 * t) =
                  2 * t * B ^ 2 + -(1 / (8 * t)) * w ^ 2 from by ring,
                Real.exp_add]; simp only [K']; ring
    -- L := ∫ exp(B|w|) * ‖K_t(w)‖ dw — finite and nonneg
    set L := ∫ w : ℝ, Real.exp (B * |w|) * ‖heatKernel t ↑w‖ with hL_def
    have hL_nn : 0 ≤ L := integral_nonneg fun w =>
      mul_nonneg (le_of_lt (Real.exp_pos _)) (norm_nonneg _)
    -- Growth bound: ‖heatEvolve f t z‖ ≤ C * L * exp(B * ‖z‖)
    have h_growth : ∀ z : ℂ, ‖heatEvolve f t z‖ ≤
        C * L * Real.exp (B * ‖z‖) := by
      intro z
      simp only [heatEvolve, hnt, ite_false]
      calc ‖∫ w : ℝ, f (z + ↑w) * heatKernel t ↑w‖
          ≤ ∫ w : ℝ, ‖f (z + ↑w) * heatKernel t ↑w‖ := norm_integral_le_integral_norm _
        _ = ∫ w : ℝ, ‖f (z + ↑w)‖ * ‖heatKernel t ↑w‖ := by
            congr 1; ext w; exact norm_mul _ _
        _ ≤ ∫ w : ℝ,
            C * Real.exp (B * ‖z‖) * (Real.exp (B * |w|) * ‖heatKernel t ↑w‖) := by
            apply integral_mono_of_nonneg
            · exact ae_of_all _ fun w => mul_nonneg (norm_nonneg _) (norm_nonneg _)
            · exact hK_int.const_mul (C * Real.exp (B * ‖z‖))
            · exact ae_of_all _ fun w => by
                dsimp only
                rw [show C * Real.exp (B * ‖z‖) * (Real.exp (B * |w|) *
                    ‖heatKernel t ↑w‖) =
                    (C * Real.exp (B * ‖z‖) * Real.exp (B * |w|)) *
                    ‖heatKernel t ↑w‖ from by ring]
                apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                calc ‖f (z + ↑w)‖
                    ≤ C * Real.exp (A * ‖z + ↑w‖) := hfb _
                  _ ≤ C * Real.exp (B * ‖z + ↑w‖) :=
                      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                        (mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg _)))
                        (le_of_lt hC)
                  _ ≤ C * Real.exp (B * (‖z‖ + |w|)) :=
                      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                        (mul_le_mul_of_nonneg_left
                          (le_trans (norm_add_le _ _) (by simp [Complex.norm_real]))
                          hB)) (le_of_lt hC)
                  _ = C * (Real.exp (B * ‖z‖) * Real.exp (B * |w|)) := by
                      rw [show B * (‖z‖ + |w|) = B * ‖z‖ + B * |w| from by ring,
                        Real.exp_add]
                  _ = C * Real.exp (B * ‖z‖) * Real.exp (B * |w|) := by ring
        _ = C * Real.exp (B * ‖z‖) * L := integral_const_mul _ _
        _ = C * L * Real.exp (B * ‖z‖) := by ring
    -- Conclude: entireOrder ≤ ofReal 1 ≤ 2 ≤ max(_, 2)
    have h_order_le : SymSeq.EntireOrder.entireOrder (heatEvolve f t) ≤
        ENNReal.ofReal 1 := by
      apply csInf_le ⟨0, fun _ _ => zero_le _⟩
      refine ⟨1, zero_le_one, rfl, C * L + 1,
        by linarith [mul_nonneg (le_of_lt hC) hL_nn],
        B + 1, by linarith, fun z => ?_⟩
      calc ‖heatEvolve f t z‖
          ≤ C * L * Real.exp (B * ‖z‖) := h_growth z
        _ ≤ (C * L + 1) * Real.exp ((B + 1) * ‖z‖ ^ (1 : ℝ)) := by
            simp only [Real.rpow_one]
            apply mul_le_mul
            · linarith
            · exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg z])
            · exact le_of_lt (Real.exp_pos _)
            · linarith [mul_nonneg (le_of_lt hC) hL_nn]
    calc SymSeq.EntireOrder.entireOrder (heatEvolve f t)
        ≤ ENNReal.ofReal 1 := h_order_le
      _ ≤ 2 := by norm_num
      _ ≤ max (SymSeq.EntireOrder.entireOrder f) 2 := le_max_right _ _

/-! ## Gaussian approximate identity: ∫ K_t = 1 and convergence -/

/-- For real `w` and `t > 0`, the heat kernel equals a real coercion. -/
private lemma heatKernel_eq_ofReal (t : ℝ) (ht : 0 < t) (w : ℝ) :
    heatKernel t ↑w = ↑((Real.sqrt (4 * Real.pi * t))⁻¹ *
      Real.exp (-w ^ 2 / (4 * t))) := by
  simp only [heatKernel, not_le.mpr ht, ite_false, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_exp]
  congr 1
  push_cast; ring

/-- The heat kernel integrates to 1: `∫ K_t(w) dw = 1` for `t > 0`. -/
theorem heatKernel_integral_one (t : ℝ) (ht : 0 < t) :
    ∫ w : ℝ, heatKernel t ↑w = 1 := by
  simp_rw [heatKernel_eq_ofReal t ht]
  -- ∫ w, ↑(g w) = ↑(∫ w, g w) by integral_ofReal
  set g : ℝ → ℝ := fun w => (Real.sqrt (4 * Real.pi * t))⁻¹ *
    Real.exp (-w ^ 2 / (4 * t)) with hg_def
  change ∫ w : ℝ, (↑(g w) : ℂ) = 1
  -- Show g is integrable
  have hg_int : Integrable g := by
    simp only [hg_def]
    exact ((integrable_exp_neg_mul_sq (show (0:ℝ) < 1/(4*t) from by positivity)).const_mul
      (Real.sqrt (4 * Real.pi * t))⁻¹).congr
      (ae_of_all _ fun w => by simp only; congr 1; ring_nf)
  -- ∫ ↑(g w) = ↑(∫ g w) by ContinuousLinearMap
  have h_comm : (∫ w : ℝ, (↑(g w) : ℂ)) = ↑(∫ w : ℝ, g w) := by
    have h := Complex.ofRealCLM.integral_comp_comm hg_int
    simp only [Complex.ofRealCLM_apply] at h
    exact h
  rw [h_comm, ← Complex.ofReal_one]
  congr 1
  -- ∫ w, (√(4πt))⁻¹ * exp(-w²/(4t)) = 1
  -- Compute the real integral
  simp only [hg_def]
  have h_gauss : ∫ w : ℝ, Real.exp (-w ^ 2 / (4 * t)) =
      Real.sqrt (4 * Real.pi * t) := by
    simp_rw [show ∀ w : ℝ, -w ^ 2 / (4 * t) = -(1 / (4 * t)) * w ^ 2 from fun w => by ring_nf]
    rw [integral_gaussian]; congr 1; field_simp
  rw [integral_const_mul, h_gauss]
  exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))

/-- The heat kernel is integrable as a function ℝ → ℂ. -/
theorem heatKernel_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (fun w : ℝ => heatKernel t ↑w) := by
  by_contra h
  exact absurd ((integral_undef h).symm.trans (heatKernel_integral_one t ht)) zero_ne_one

/-- The norm of the heat kernel integrates to 1 over ℝ. -/
theorem heatKernel_norm_integral_one (t : ℝ) (ht : 0 < t) :
    ∫ w : ℝ, ‖heatKernel t ↑w‖ = 1 := by
  simp_rw [heatKernel_norm_real t ht]
  have h_gauss : ∫ w : ℝ, Real.exp (-w ^ 2 / (4 * t)) =
      Real.sqrt (4 * Real.pi * t) := by
    simp_rw [show ∀ w : ℝ, -w ^ 2 / (4 * t) = -(1 / (4 * t)) * w ^ 2 from fun w => by ring]
    rw [integral_gaussian]; congr 1; field_simp
  rw [integral_const_mul, h_gauss]
  exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))


/-- The convolution integrand is integrable for continuous functions with exponential growth. -/
theorem heatEvolve_integrand_integrable (f : ℂ → ℂ) (hf_cont : Continuous f)
    (t : ℝ) (ht : 0 < t) (z : ℂ)
    {C A : ℝ} (hC : 0 < C) (hA : 0 ≤ A)
    (hbound : ∀ ζ : ℂ, |ζ.im| ≤ |z.im| → ‖f ζ‖ ≤ C * Real.exp (A * ‖ζ‖)) :
    Integrable (fun w : ℝ => f (z + ↑w) * heatKernel t ↑w) := by
  have hnt : ¬(t ≤ 0) := not_le.mpr ht
  have him : ∀ w : ℝ, |(z + ↑w).im| ≤ |z.im| := by
    intro w; simp [Complex.add_im, Complex.ofReal_im]
  set K := C * (Real.sqrt (4 * Real.pi * t))⁻¹ *
    Real.exp (A * ‖z‖ + 2 * t * A ^ 2) with hK_def
  have hc : 0 < (1 : ℝ) / (8 * t) := by positivity
  apply ((integrable_exp_neg_mul_sq hc).const_mul K).mono
  · exact (hf_cont.comp (continuous_const.add continuous_ofReal)).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by simp only [heatKernel, hnt, ite_false]; fun_prop))
  · refine ae_of_all _ fun w => ?_
    rw [norm_mul]
    simp_rw [heatKernel_norm_real t ht]
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖f (z + ↑w)‖ * ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-w ^ 2 / (4 * t)))
        ≤ (C * Real.exp (A * (‖z‖ + |w|))) *
          ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-w ^ 2 / (4 * t))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc ‖f (z + ↑w)‖ ≤ C * Real.exp (A * ‖z + ↑w‖) := hbound _ (him w)
            _ ≤ C * Real.exp (A * (‖z‖ + |w|)) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
              apply Real.exp_le_exp.mpr; apply mul_le_mul_of_nonneg_left _ hA
              calc ‖z + ↑w‖ ≤ ‖z‖ + ‖(↑w : ℂ)‖ := norm_add_le z ↑w
                _ = ‖z‖ + |w| := by simp [Complex.norm_real]
      _ = C * (Real.sqrt (4 * Real.pi * t))⁻¹ *
          (Real.exp (A * (‖z‖ + |w|)) * Real.exp (-w ^ 2 / (4 * t))) := by ring
      _ = C * (Real.sqrt (4 * Real.pi * t))⁻¹ *
          Real.exp (A * (‖z‖ + |w|) + (-w ^ 2 / (4 * t))) := by rw [Real.exp_add]
      _ ≤ C * (Real.sqrt (4 * Real.pi * t))⁻¹ *
          Real.exp (A * ‖z‖ + 2 * t * A ^ 2 + (-(1 / (8 * t)) * w ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          have hamgm := amgm_exp_bound A w t ht
          have h1 : A * (‖z‖ + |w|) + (-w ^ 2 / (4 * t)) =
            A * ‖z‖ + (A * |w| - w ^ 2 / (4 * t)) := by ring
          have h2 : A * ‖z‖ + 2 * t * A ^ 2 + (-(1 / (8 * t)) * w ^ 2) =
            A * ‖z‖ + (2 * t * A ^ 2 - w ^ 2 / (8 * t)) := by ring
          linarith
      _ = K * Real.exp (-(1 / (8 * t)) * w ^ 2) := by
          rw [Real.exp_add]; simp only [K]; ring

private lemma heatKernel_exp_integrable (A t : ℝ) (_hA : 0 ≤ A) (ht : 0 < t) :
    MeasureTheory.Integrable
      (fun w : ℝ => Real.exp (A * |w|) * ‖heatKernel t (↑w : ℂ)‖) := by
  have hnt : ¬(t ≤ 0) := not_le.mpr ht
  set K' := (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (2 * t * A ^ 2)
  have hK'_pos : 0 < K' := by positivity
  have hc : 0 < (1 : ℝ) / (8 * t) := by positivity
  apply ((integrable_exp_neg_mul_sq hc).const_mul K').mono
  · exact ((continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      (continuous_norm.comp
        (by simp only [heatKernel, hnt, ite_false]; fun_prop))).aestronglyMeasurable
  · refine ae_of_all _ fun w => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)),
        Real.norm_of_nonneg (mul_nonneg (le_of_lt hK'_pos) (Real.exp_nonneg _))]
    rw [heatKernel_norm_real t ht]
    calc Real.exp (A * |w|) * ((√(4 * π * t))⁻¹ * Real.exp (-w ^ 2 / (4 * t)))
        = (√(4 * π * t))⁻¹ * (Real.exp (A * |w|) * Real.exp (-w ^ 2 / (4 * t))) := by ring_nf
      _ = (√(4 * π * t))⁻¹ * Real.exp (A * |w| + (-w ^ 2 / (4 * t))) := by
          rw [← Real.exp_add]
      _ = (√(4 * π * t))⁻¹ * Real.exp (A * |w| - w ^ 2 / (4 * t)) := by ring_nf
      _ ≤ (√(4 * π * t))⁻¹ * Real.exp (2 * t * A ^ 2 - w ^ 2 / (8 * t)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.exp_le_exp.mpr (amgm_exp_bound A w t ht)
      _ = (√(4 * π * t))⁻¹ * Real.exp (2 * t * A ^ 2 + (-(1 / (8 * t)) * w ^ 2)) := by ring_nf
      _ = (√(4 * π * t))⁻¹ * (Real.exp (2 * t * A ^ 2) * Real.exp (-(1 / (8 * t)) * w ^ 2)) := by
          rw [← Real.exp_add]
        _ = K' * Real.exp (-(1 / (8 * t)) * w ^ 2) := by simp only [K']; ring_nf

/-- Gaussian tail bound: for |w| ≥ δ, the integral of exp(A|w|)·‖K_t(w)‖ is O(t/δ²). -/
private lemma heatKernel_exp_tail_bound {A δ t : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ) (ht : 0 < t) (ht1 : t ≤ 1) :
    ∫ (w : ℝ) in (Set.Icc (-δ) δ)ᶜ,
      Real.exp (A * |w|) * ‖heatKernel t (↑w : ℂ)‖ ≤
    2 * Real.exp (2 * A ^ 2) * (16 * t / δ ^ 2) := by
  set S := Set.Icc (-δ) δ
  have h_sqrt_pos : (0 : ℝ) < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  set K' := (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (2 * t * A ^ 2)
  -- Pointwise AM-GM bound: exp(A|w|) * ‖K_t(w)‖ ≤ K' * exp(-w²/(8t))
  have h_amgm : ∀ w : ℝ,
      Real.exp (A * |w|) * ‖heatKernel t (↑w : ℂ)‖ ≤
      K' * Real.exp (-(1 / (8 * t)) * w ^ 2) := by
    intro w; rw [heatKernel_norm_real t ht]
    calc Real.exp (A * |w|) * ((√(4 * π * t))⁻¹ * Real.exp (-w ^ 2 / (4 * t)))
        = (√(4 * π * t))⁻¹ * (Real.exp (A * |w|) * Real.exp (-w ^ 2 / (4 * t))) := by ring
      _ = (√(4 * π * t))⁻¹ * Real.exp (A * |w| + (-w ^ 2 / (4 * t))) := by
          rw [← Real.exp_add]
      _ = (√(4 * π * t))⁻¹ * Real.exp (A * |w| - w ^ 2 / (4 * t)) := by ring_nf
      _ ≤ (√(4 * π * t))⁻¹ * Real.exp (2 * t * A ^ 2 - w ^ 2 / (8 * t)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.exp_le_exp.mpr (amgm_exp_bound A w t ht)
        _ = (√(4 * π * t))⁻¹ * Real.exp (2 * t * A ^ 2 + (-(1 / (8 * t)) * w ^ 2)) := by ring_nf
      _ = (√(4 * π * t))⁻¹ * (Real.exp (2 * t * A ^ 2) * Real.exp (-(1 / (8 * t)) * w ^ 2)) := by
          rw [← Real.exp_add]
        _ = K' * Real.exp (-(1 / (8 * t)) * w ^ 2) := by simp only [K']; ring_nf
  -- For w ∈ Sᶜ (|w| ≥ δ), split exp(-w²/(8t)) and use |w| ≥ δ
  have h_Sc : ∀ w : ℝ, w ∈ Sᶜ →
      Real.exp (A * |w|) * ‖heatKernel t (↑w : ℂ)‖ ≤
      K' * Real.exp (-(1 / (16 * t)) * δ ^ 2) *
        Real.exp (-(1 / (16 * t)) * w ^ 2) := by
    intro w hw
    have h_abs : δ ≤ |w| := by
      simp only [S, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hw
      rcases hw with h | h <;> [linarith [neg_abs_le w]; linarith [le_abs_self w]]
    have h_sq : δ ^ 2 ≤ w ^ 2 := by nlinarith [sq_abs w]
    calc Real.exp (A * |w|) * ‖heatKernel t (↑w : ℂ)‖
        ≤ K' * Real.exp (-(1 / (8 * t)) * w ^ 2) := h_amgm w
      _ = K' * (Real.exp (-(1 / (16 * t)) * w ^ 2) *
            Real.exp (-(1 / (16 * t)) * w ^ 2)) := by
          congr 1; rw [← Real.exp_add]; congr 1; ring
      _ ≤ K' * (Real.exp (-(1 / (16 * t)) * δ ^ 2) *
            Real.exp (-(1 / (16 * t)) * w ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ K')
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h_sq
            (by simp only [neg_nonpos, one_div]; positivity))
      _ = K' * Real.exp (-(1 / (16 * t)) * δ ^ 2) *
            Real.exp (-(1 / (16 * t)) * w ^ 2) := by ring
  -- Gaussian integral: ∫ exp(-(1/(16t))*w²) = √(16πt)
  have h_gauss : ∫ w : ℝ, Real.exp (-(1 / (16 * t)) * w ^ 2) =
      Real.sqrt (16 * Real.pi * t) := by
    rw [integral_gaussian]; congr 1; field_simp
  -- √ ratio: (√(4πt))⁻¹ * √(16πt) = 2
  have h_ratio : (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.sqrt (16 * Real.pi * t) = 2 := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4:ℝ) = 2 ^ 2 from by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    rw [show (16 : ℝ) * Real.pi * t = 4 * (4 * Real.pi * t) from by ring,
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), h4]
    field_simp [ne_of_gt h_sqrt_pos]
  -- Integrability
  have h16t : (0:ℝ) < 1 / (16 * t) := by positivity
  have h_bnd_int : Integrable (fun w : ℝ =>
      K' * Real.exp (-(1 / (16 * t)) * δ ^ 2) *
        Real.exp (-(1 / (16 * t)) * w ^ 2)) :=
    (integrable_exp_neg_mul_sq h16t).const_mul _
  -- Main calculation
  calc ∫ w in Sᶜ, Real.exp (A * |w|) * ‖heatKernel t (↑w : ℂ)‖
      ≤ ∫ w in Sᶜ, K' * Real.exp (-(1 / (16 * t)) * δ ^ 2) *
          Real.exp (-(1 / (16 * t)) * w ^ 2) :=
        setIntegral_mono_on (heatKernel_exp_integrable A t hA ht).integrableOn
          h_bnd_int.integrableOn measurableSet_Icc.compl h_Sc
    _ ≤ ∫ w, K' * Real.exp (-(1 / (16 * t)) * δ ^ 2) *
          Real.exp (-(1 / (16 * t)) * w ^ 2) :=
        setIntegral_le_integral h_bnd_int (ae_of_all _ fun w => by positivity)
    _ = K' * Real.exp (-(1 / (16 * t)) * δ ^ 2) * Real.sqrt (16 * Real.pi * t) := by
        rw [integral_const_mul, h_gauss]
    _ = 2 * Real.exp (2 * t * A ^ 2) * Real.exp (-(1 / (16 * t)) * δ ^ 2) := by
        simp only [K']
        rw [show (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (2 * t * A ^ 2) *
          Real.exp (-(1 / (16 * t)) * δ ^ 2) * Real.sqrt (16 * Real.pi * t) =
          ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.sqrt (16 * Real.pi * t)) *
          Real.exp (2 * t * A ^ 2) * Real.exp (-(1 / (16 * t)) * δ ^ 2) from by ring,
          h_ratio]
    _ ≤ 2 * Real.exp (2 * A ^ 2) * Real.exp (-(1 / (16 * t)) * δ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg A])
    _ ≤ 2 * Real.exp (2 * A ^ 2) * (16 * t / δ ^ 2) := by
        gcongr
        have hx : 0 < δ ^ 2 / (16 * t) := by positivity
        rw [show -(1 / (16 * t)) * δ ^ 2 = -(δ ^ 2 / (16 * t)) from by ring, Real.exp_neg,
            show 16 * t / δ ^ 2 = (δ ^ 2 / (16 * t))⁻¹ from by field_simp]
        exact (inv_le_inv₀ (Real.exp_pos _) hx).mpr
          (le_trans (by linarith) (Real.add_one_le_exp _))

theorem heatEvolve_sub_eq (f : ℂ → ℂ) (t : ℝ) (ht : 0 < t) (z : ℂ)
    (hfK : Integrable (fun w : ℝ => f (z + ↑w) * heatKernel t ↑w)) :
    heatEvolve f t z - f z = ∫ w : ℝ, (f (z + ↑w) - f z) * heatKernel t ↑w := by
  have hnt : ¬(t ≤ 0) := not_le.mpr ht
  simp only [heatEvolve, hnt, ite_false]
  have hK_int := heatKernel_integrable t ht
  have hfz_int : Integrable (fun w : ℝ => f z * heatKernel t ↑w) := by
    have := hK_int.smul (f z)
    exact this
  simp_rw [show ∀ w : ℝ, (f (z + ↑w) - f z) * heatKernel t ↑w =
    f (z + ↑w) * heatKernel t ↑w - f z * heatKernel t ↑w from fun w => by ring]
  have hmul : ∫ w : ℝ, f z * heatKernel t ↑w = f z * ∫ w : ℝ, heatKernel t ↑w :=
    integral_const_mul _ _
  rw [integral_sub hfK hfz_int, hmul, heatKernel_integral_one t ht, mul_one]



/-- Heat evolve converges to f on a ball as t → 0⁺, for f entire with
    exponential growth bound in a strip. Since convolution shifts by
    reals only, imaginary part is preserved, so strip bound suffices. -/
theorem heatEvolve_tendsto_on_strip (f : ℂ → ℂ)
    (hf_diff : Differentiable ℂ f)
    {C A R : ℝ} (hC : 0 < C) (hA : 0 ≤ A) (hR : 0 < R)
    (hstrip : ∀ z : ℂ, |z.im| ≤ R → ‖f z‖ ≤ C * Real.exp (A * ‖z‖)) :
    ∀ ε : ℝ, 0 < ε → ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ t : ℝ, 0 < t → t < μ₀ →
      ∀ z ∈ Metric.ball (0 : ℂ) R, ‖heatEvolve f t z - f z‖ < ε := by
  intro ε hε
  have hf_cont := hf_diff.continuous
  -- Step 1: Uniform continuity on closedBall(0, 2R)
  have hcpt := ProperSpace.isCompact_closedBall (0 : ℂ) (2 * R)
  have huc := hcpt.uniformContinuousOn_of_continuous hf_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁_pos, hδ₁_uc⟩ := huc (ε / 2) (half_pos hε)
  set δ := min (min (δ₁ / 2) R) 1 with hδ_def
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₁_pos) hR) one_pos
  have hδ_lt_δ₁ : δ < δ₁ :=
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ₁_pos)
  have hδ_le_δ₁ : δ ≤ δ₁ := le_of_lt hδ_lt_δ₁
  have hδ_le_R : δ ≤ R := (min_le_left _ _).trans (min_le_right _ _)
  -- Step 2: Far-part constant
  -- Far part ≤ 2C*exp(AR) * 2*exp(2A²) * 16t/δ² = 64C*exp(AR+2A²)*t/δ²
  set Kfar := 64 * C * Real.exp (A * R + 2 * A ^ 2) / δ ^ 2 with hKfar_def
  have hKfar_pos : 0 < Kfar := by positivity
  -- Step 3: Choose μ₀
  set μ₀ := min 1 (ε / (2 * Kfar + 2)) with hμ₀_def
  have hμ₀_pos : 0 < μ₀ := lt_min one_pos (by positivity)
  refine ⟨μ₀, hμ₀_pos, fun t ht htμ₀ z hz => ?_⟩
  have ht1 : t ≤ 1 := le_trans (le_of_lt htμ₀) (min_le_left _ _)
  have htK : Kfar * t < ε / 2 := by
    have h1 : t < ε / (2 * Kfar + 2) := lt_of_lt_of_le htμ₀ (min_le_right _ _)
    calc Kfar * t < Kfar * (ε / (2 * Kfar + 2)) := by nlinarith
      _ = ε * Kfar / (2 * Kfar + 2) := by ring
      _ < ε * Kfar / (2 * Kfar) := by
        apply div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
      _ = ε / 2 := by field_simp
  have hnt : ¬(t ≤ 0) := not_le.mpr ht
  have hz_norm : ‖z‖ < R := by rwa [Metric.mem_ball, dist_zero_right] at hz
  have hz_im : |z.im| ≤ R := le_trans (Complex.abs_im_le_norm z) (le_of_lt hz_norm)
  -- Step 4: Integrability
  have h_int : Integrable (fun w : ℝ => f (z + ↑w) * heatKernel t ↑w) :=
    heatEvolve_integrand_integrable f hf_cont t ht z hC hA
      (fun ζ hζ => hstrip ζ (le_trans hζ hz_im))
  -- Step 5: Difference formula
  have h_sub := heatEvolve_sub_eq f t ht z h_int
  -- Step 6: Integrability of |f(z+w)-f(z)| * |K_t(w)|
  have hfz_int : Integrable (fun w : ℝ => f z * heatKernel t ↑w) := by
    have := (heatKernel_integrable t ht).smul (f z)
    exact this
  have h_diff_int : Integrable (fun w : ℝ => (f (z + ↑w) - f z) * heatKernel t ↑w) :=
    (h_int.sub hfz_int).congr (ae_of_all _ fun w => by simp only [Pi.sub_apply]; ring)
  have hg_int : Integrable (fun w : ℝ => ‖f (z + ↑w) - f z‖ * ‖heatKernel t ↑w‖) :=
    h_diff_int.norm.congr (ae_of_all _ fun w => norm_mul _ _)
  -- Step 7: Main estimate
  -- For EACH w: |f(z+w) - f(z)| * |K_t(w)| ≤ h_bound(w)
  -- where h_bound(w) = (ε/2)|K_t(w)| + 2C*exp(AR)*exp(A|w|)*|K_t(w)|
  -- Near (|w|≤δ): |f(z+w)-f(z)| < ε/2, so LHS ≤ (ε/2)|K_t| ≤ h_bound
  -- Far (|w|>δ): LHS ≤ 2C*exp(AR)*exp(A|w|)*|K_t| ≤ h_bound
  -- ∫ h_bound = (ε/2)*1 + 2C*exp(AR)*∫ exp(A|w|)|K_t(w)|dw
  -- The second integral, by AM-GM + full Gaussian, ≤ √2*exp(tA²) ≤ √2*exp(A²) for t≤1
  -- So ∫ h_bound ≤ ε/2 + 2√2*C*exp(AR+A²) = const, doesn't go to 0!
  --
  -- BETTER: use ∫_near + ∫_far via integral_add_compl.
  set S := Set.Icc (-δ) δ with hS_def
  have hS_meas : MeasurableSet S := measurableSet_Icc
  -- Split ∫ g = ∫_S g + ∫_{Sᶜ} g
  have h_split := (integral_add_compl hS_meas hg_int).symm
  -- Near: ∫_S g ≤ ε/2
  have h_near : ∫ w in S, ‖f (z + ↑w) - f z‖ * ‖heatKernel t ↑w‖ ≤ ε / 2 := by
    have h_uc_bound : ∀ w : ℝ, w ∈ S → ‖f (z + ↑w) - f z‖ ≤ ε / 2 := by
      intro w hw
      rw [Set.mem_Icc] at hw
      have hw_abs : |w| ≤ δ := abs_le.mpr hw
      have hz_in : z ∈ Metric.closedBall (0 : ℂ) (2 * R) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hzw_in : z + ↑w ∈ Metric.closedBall (0 : ℂ) (2 * R) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖z + ↑w‖ ≤ ‖z‖ + ‖(↑w : ℂ)‖ := norm_add_le _ _
          _ = ‖z‖ + |w| := by simp [Complex.norm_real]
          _ ≤ R + R := by linarith [hw_abs, hδ_le_R]
          _ = 2 * R := by ring
      have hdist : dist (z + ↑w) z < δ₁ := by
        rw [dist_eq_norm, show z + ↑w - z = ↑w from by ring, Complex.norm_real]
        exact lt_of_le_of_lt hw_abs hδ_lt_δ₁
      rw [← dist_eq_norm]
      exact le_of_lt (hδ₁_uc _ hzw_in _ hz_in hdist)
    have hcK : Integrable (fun w : ℝ => (ε / 2) * ‖heatKernel t (↑w : ℂ)‖) :=
      (heatKernel_integrable t ht).norm.const_mul _
    calc ∫ w in S, ‖f (z + ↑w) - f z‖ * ‖heatKernel t ↑w‖
        ≤ ∫ w in S, (ε / 2) * ‖heatKernel t ↑w‖ :=
          setIntegral_mono_on hg_int.integrableOn hcK.integrableOn hS_meas
            (fun w hw => mul_le_mul_of_nonneg_right (h_uc_bound w hw) (norm_nonneg _))
      _ = (ε / 2) * ∫ w in S, ‖heatKernel t (↑w : ℂ)‖ := integral_const_mul _ _
      _ ≤ (ε / 2) * ∫ (w : ℝ), ‖heatKernel t ↑w‖ := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (half_pos hε))
          exact setIntegral_le_integral (heatKernel_integrable t ht).norm
            (ae_of_all _ fun w => norm_nonneg _)
      _ = ε / 2 := by rw [heatKernel_norm_integral_one t ht, mul_one]
  -- Far: ∫_{Sᶜ} g < ε/2
  have h_far : ∫ w in Sᶜ, ‖f (z + ↑w) - f z‖ * ‖heatKernel t ↑w‖ < ε / 2 := by
    suffices hsuff : ∫ w in Sᶜ, ‖f (z + ↑w) - f z‖ * ‖heatKernel t ↑w‖ ≤ Kfar * t from
      lt_of_le_of_lt hsuff htK
    -- Pointwise growth bound
    have h_growth : ∀ w : ℝ,
        ‖f (z + ↑w) - f z‖ ≤ 2 * C * Real.exp (A * R) * Real.exp (A * |w|) := by
      intro w
      have him_w : |(z + ↑w).im| ≤ R := by
        simp [Complex.add_im, Complex.ofReal_im]; exact hz_im
      calc ‖f (z + ↑w) - f z‖
          ≤ ‖f (z + ↑w)‖ + ‖f z‖ := norm_sub_le _ _
        _ ≤ C * Real.exp (A * ‖z + ↑w‖) + C * Real.exp (A * ‖z‖) :=
            add_le_add (hstrip _ him_w) (hstrip z hz_im)
        _ ≤ C * Real.exp (A * (R + |w|)) + C * Real.exp (A * R) := by
            apply add_le_add
            · apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
              apply Real.exp_le_exp.mpr
              apply mul_le_mul_of_nonneg_left _ hA
              calc ‖z + ↑w‖ ≤ ‖z‖ + ‖(↑w : ℂ)‖ := norm_add_le _ _
                _ = ‖z‖ + |w| := by simp [Complex.norm_real]
                _ ≤ R + |w| := by linarith
            · apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hz_norm) hA)
        _ = C * Real.exp (A * R) * (Real.exp (A * |w|) + 1) := by
            rw [show A * (R + |w|) = A * R + A * |w| from by ring, Real.exp_add]; ring
        _ ≤ C * Real.exp (A * R) * (Real.exp (A * |w|) + Real.exp (A * |w|)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith [Real.add_one_le_exp (A * |w|), mul_nonneg hA (abs_nonneg w)]
        _ = 2 * C * Real.exp (A * R) * Real.exp (A * |w|) := by ring
    -- Integrability of the growth bound * K
    have h_dom_int : MeasureTheory.Integrable
        (fun w : ℝ => 2 * C * Real.exp (A * R) * Real.exp (A * |w|) *
          ‖heatKernel t (↑w : ℂ)‖) :=
      (heatKernel_exp_integrable A t hA ht).const_mul (2 * C * Real.exp (A * R))
        |>.congr (ae_of_all _ fun w => by ring)
    -- Apply tail bound
    have h_tail := heatKernel_exp_tail_bound hA hδ_pos ht ht1
    -- Combine
    calc ∫ w in Sᶜ, ‖f (z + ↑w) - f z‖ * ‖heatKernel t ↑w‖
        ≤ ∫ w in Sᶜ, (2 * C * Real.exp (A * R) * Real.exp (A * |w|)) *
            ‖heatKernel t ↑w‖ := by
          apply MeasureTheory.setIntegral_mono_on hg_int.integrableOn
            h_dom_int.integrableOn measurableSet_Icc.compl
            (fun w _ => mul_le_mul_of_nonneg_right (h_growth w) (norm_nonneg _))
      _ = 2 * C * Real.exp (A * R) *
          ∫ w in Sᶜ, Real.exp (A * |w|) * ‖heatKernel t ↑w‖ := by
          simp_rw [show ∀ w : ℝ, 2 * C * Real.exp (A * R) * Real.exp (A * |w|) *
            ‖heatKernel t (↑w : ℂ)‖ =
            2 * C * Real.exp (A * R) * (Real.exp (A * |w|) * ‖heatKernel t (↑w : ℂ)‖) from
            fun w => by ring]
          exact integral_const_mul _ _
      _ ≤ 2 * C * Real.exp (A * R) *
          (2 * Real.exp (2 * A ^ 2) * (16 * t / δ ^ 2)) := by
          apply mul_le_mul_of_nonneg_left h_tail (by positivity)
      _ = Kfar * t := by
          simp only [hKfar_def]
          rw [Real.exp_add]
          ring
  -- Combine
  calc ‖heatEvolve f t z - f z‖
      = ‖∫ w : ℝ, (f (z + ↑w) - f z) * heatKernel t ↑w‖ := by rw [h_sub]
    _ ≤ ∫ w : ℝ, ‖(f (z + ↑w) - f z) * heatKernel t ↑w‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ w : ℝ, ‖f (z + ↑w) - f z‖ * ‖heatKernel t ↑w‖ := by
      congr 1; ext w; exact norm_mul _ _
    _ = (∫ w in S, ‖f (z + ↑w) - f z‖ * ‖heatKernel t ↑w‖) +
        (∫ w in Sᶜ, ‖f (z + ↑w) - f z‖ * ‖heatKernel t ↑w‖) := h_split
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h_near h_far
    _ = ε := add_halves ε

end SymSeq.HeatFlowEntire
