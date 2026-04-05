import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lemmas for the Pólya criterion proof

## Proved here

* `cosine_transform_imag_axis_pos`: The cosine transform of a nonneg
  continuous integrable kernel is strictly positive on the imaginary axis.
  `F(iy) = ∫ cosh(yu) ψ(u) du > 0` for all `y`.

* `norm_complex_cos_le_cosh`: `‖cos((x+iy)u)‖ ≤ cosh(yu)`.

* `cosine_transform_norm_bound`: `‖F(z)‖ ≤ F(i·Im z)` when F equals the
  cosine integral.

## Note

The Pólya criterion requires showing zeros cannot exist OFF the imaginary
axis either (the case `Re(z) ≠ 0, Im(z) ≠ 0`). This uses positive-definite
function theory (Bochner/Krein), handled in `PolyaPositiveKernel.lean`.

All theorems in this file are proven (no sorry).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

open Complex Real MeasureTheory Filter Topology Set

/-! ## 1. Norm of complex cos is bounded by cosh -/

/-- `|cos((x+iy)·u)|² = cos²(xu) · cosh²(yu) + sin²(xu) · sinh²(yu)`.
Since `sin² + cos² = 1` and `cosh² - sinh² = 1`, this equals
`cos²(xu) + sinh²(yu)`. -/
theorem normSq_complex_cos_mul (x y u : ℝ) :
    Complex.normSq (Complex.cos ((↑x + ↑y * I) * ↑u)) =
      Real.cos (x * u) ^ 2 + Real.sinh (y * u) ^ 2 := by
  have hzu : (↑x + ↑y * I) * (↑u : ℂ) = ↑(x * u) + ↑(y * u) * I := by push_cast; ring
  rw [hzu, Complex.cos_add_mul_I]
  -- cos ↑(xu) = ↑(Real.cos(xu)), etc.
  rw [← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
  -- normSq (↑a * ↑b - ↑c * ↑d * I) = (a*b)² + (c*d)²
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im]
  ring_nf
  have h_cosh_sq : Real.cosh (u * y) ^ 2 = 1 + Real.sinh (u * y) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (u * y)]
  have h_cs : Real.cos (x * u) ^ 2 + Real.sin (x * u) ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq (x * u)]
  nlinarith [sq_nonneg (Real.cos (x * u)), sq_nonneg (Real.sin (x * u)),
             sq_nonneg (Real.sinh (u * y)), sq_nonneg (Real.cosh (u * y))]

/-- `‖cos(z·u)‖ ≤ cosh(Im(z)·u)` for `z = x + iy`.
Follows from `cos²(xu) + sinh²(yu) ≤ cosh²(yu)`. -/
theorem norm_complex_cos_le_cosh (x y u : ℝ) :
    ‖Complex.cos ((↑x + ↑y * I) * ↑u)‖ ≤ Real.cosh (y * u) := by
  rw [Complex.norm_def]
  rw [show Complex.normSq (Complex.cos ((↑x + ↑y * I) * ↑u)) =
    Real.cos (x * u) ^ 2 + Real.sinh (y * u) ^ 2 from normSq_complex_cos_mul x y u]
  -- Need: √(cos²(xu) + sinh²(yu)) ≤ cosh(yu)
  -- Since cos²(xu) + sinh²(yu) ≤ 1 + sinh²(yu) = cosh²(yu) and cosh ≥ 0:
  have h1 : Real.cos (x * u) ^ 2 ≤ 1 := by
    nlinarith [Real.cos_le_one (x * u), Real.neg_one_le_cos (x * u),
               sq_abs (Real.cos (x * u))]
  have h2 : Real.cosh (y * u) ^ 2 = 1 + Real.sinh (y * u) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (y * u)]
  calc √(Real.cos (x * u) ^ 2 + Real.sinh (y * u) ^ 2)
      ≤ √(Real.cosh (y * u) ^ 2) := by
        apply Real.sqrt_le_sqrt; linarith
    _ = |Real.cosh (y * u)| := Real.sqrt_sq_eq_abs _
    _ = Real.cosh (y * u) := abs_of_nonneg (Real.cosh_pos _).le

/-! ## 2. Cosh integral positivity (imaginary axis) -/

/-- If `ψ : ℝ → ℝ` is continuous, nonneg, integrable, nonzero somewhere,
and `cosh(y·) * ψ` is integrable, then `∫ cosh(yu) ψ(u) du > 0`. -/
theorem cosh_weighted_integral_pos
    (ψ : ℝ → ℝ) (hψ_cont : Continuous ψ) (hψ_nn : ∀ u, 0 ≤ ψ u)
    (hψ_int : Integrable ψ) (hψ_ne : ∃ u₀, 0 < ψ u₀)
    (y : ℝ) (hψ_cosh_int : Integrable (fun u => Real.cosh (y * u) * ψ u)) :
    (0 : ℝ) < ∫ u, Real.cosh (y * u) * ψ u := by
  obtain ⟨u₀, hu₀⟩ := hψ_ne
  have h_cosh_ge : ∀ u, 1 ≤ Real.cosh (y * u) := fun u => Real.one_le_cosh (y * u)
  -- ∫ ψ > 0 from continuity + nonneg + nonzero at a point
  have h_psi_pos : 0 < ∫ u, ψ u :=
    integral_pos_of_integrable_nonneg_nonzero hψ_cont hψ_int
      (fun u => hψ_nn u) hu₀.ne'
  -- cosh·ψ ≥ ψ pointwise, both integrable → ∫ cosh·ψ ≥ ∫ ψ > 0
  calc 0 < ∫ u, ψ u := h_psi_pos
    _ ≤ ∫ u, Real.cosh (y * u) * ψ u := by
        apply MeasureTheory.integral_mono hψ_int hψ_cosh_int
        intro u; nlinarith [h_cosh_ge u, hψ_nn u]

/-! ## 3. Positive semidefiniteness of cosine kernels -/

/-- The real-axis cosine kernel associated to `ψ`. -/
def cosineKernel (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u : ℝ, Real.cos (t * u) * ψ u

private theorem integrable_cosine_kernel_term
    (ψ : ℝ → ℝ) (hψ_int : Integrable ψ)
    {n : ℕ} (t : Fin n → ℝ) (c : Fin n → ℝ) (i j : Fin n) :
    Integrable (fun u : ℝ => (c i * c j * Real.cos ((t i - t j) * u)) * ψ u) := by
  refine hψ_int.bdd_mul (c := |c i * c j|) ?_ ?_
  · fun_prop
  · refine Filter.Eventually.of_forall ?_
    intro u
    rw [Real.norm_eq_abs]
    have hcos : |Real.cos ((t i - t j) * u)| ≤ 1 := Real.abs_cos_le_one _
    calc
      |c i * c j * Real.cos ((t i - t j) * u)|
          = |c i * c j| * |Real.cos ((t i - t j) * u)| := by rw [abs_mul]
      _ ≤ |c i * c j| * 1 := by
          gcongr
      _ = |c i * c j| := by ring

private theorem cosine_kernel_quadratic_form_pointwise
    {n : ℕ} (t : Fin n → ℝ) (c : Fin n → ℝ) (u : ℝ) :
    (∑ i, ∑ j, c i * c j * Real.cos ((t i - t j) * u)) =
      (∑ i, c i * Real.cos (t i * u)) ^ 2 +
        (∑ i, c i * Real.sin (t i * u)) ^ 2 := by
  calc
    (∑ i, ∑ j, c i * c j * Real.cos ((t i - t j) * u))
        = ∑ i, ∑ j,
            ((c i * Real.cos (t i * u)) * (c j * Real.cos (t j * u)) +
             (c i * Real.sin (t i * u)) * (c j * Real.sin (t j * u))) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [sub_mul, Real.cos_sub]
            ring
    _ = ∑ i,
          ((c i * Real.cos (t i * u)) * ∑ j, c j * Real.cos (t j * u) +
            (c i * Real.sin (t i * u)) * ∑ j, c j * Real.sin (t j * u)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = (∑ i, c i * Real.cos (t i * u)) * (∑ j, c j * Real.cos (t j * u)) +
          (∑ i, c i * Real.sin (t i * u)) * (∑ j, c j * Real.sin (t j * u)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ = (∑ i, c i * Real.cos (t i * u)) ^ 2 +
          (∑ i, c i * Real.sin (t i * u)) ^ 2 := by
            ring

/-- The integrated Toeplitz quadratic form of a nonnegative cosine kernel is nonnegative. -/
theorem cosine_kernel_quadratic_form_integral_nonneg
    (ψ : ℝ → ℝ) (hψ_nn : ∀ u, 0 ≤ ψ u) (hψ_int : Integrable ψ)
    {n : ℕ} (t : Fin n → ℝ) (c : Fin n → ℝ) :
    0 ≤ ∫ u : ℝ, ∑ i, ∑ j, ((c i * c j * Real.cos ((t i - t j) * u)) * ψ u) := by
  have h_int_sum :
      Integrable
        (fun u : ℝ =>
          ∑ i, ∑ j, ((c i * c j * Real.cos ((t i - t j) * u)) * ψ u)) := by
    refine MeasureTheory.integrable_finset_sum _ ?_
    intro i _
    refine MeasureTheory.integrable_finset_sum _ ?_
    intro j _
    exact integrable_cosine_kernel_term ψ hψ_int t c i j
  have h_nonneg :
      0 ≤ ∫ u : ℝ, ∑ i, ∑ j, ((c i * c j * Real.cos ((t i - t j) * u)) * ψ u) := by
    refine MeasureTheory.integral_nonneg ?_
    intro u
    simp only [Pi.zero_apply]
    have hfactor :
        (∑ i, ∑ j, c i * c j * Real.cos ((t i - t j) * u) * ψ u) =
          (∑ i, ∑ j, c i * c j * Real.cos ((t i - t j) * u)) * ψ u := by
      calc
        (∑ i, ∑ j, c i * c j * Real.cos ((t i - t j) * u) * ψ u)
            = ∑ i, ((∑ j, c i * c j * Real.cos ((t i - t j) * u)) * ψ u) := by
                apply Finset.sum_congr rfl
                intro i _
                rw [← Finset.sum_mul]
        _ = (∑ i, ∑ j, c i * c j * Real.cos ((t i - t j) * u)) * ψ u := by
              rw [← Finset.sum_mul]
    rw [hfactor, cosine_kernel_quadratic_form_pointwise]
    have hsquares :
        0 ≤
          (∑ i, c i * Real.cos (t i * u)) ^ 2 +
            (∑ i, c i * Real.sin (t i * u)) ^ 2 := by
      nlinarith [sq_nonneg (∑ i, c i * Real.cos (t i * u)),
        sq_nonneg (∑ i, c i * Real.sin (t i * u))]
    exact mul_nonneg hsquares (hψ_nn u)
  exact h_nonneg

/-- The Toeplitz quadratic form of a nonnegative cosine kernel is nonnegative. -/
theorem cosine_kernel_quadratic_form_nonneg
    (ψ : ℝ → ℝ) (hψ_nn : ∀ u, 0 ≤ ψ u) (hψ_int : Integrable ψ)
    {n : ℕ} (t : Fin n → ℝ) (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * cosineKernel ψ (t i - t j) := by
  have hbase := cosine_kernel_quadratic_form_integral_nonneg ψ hψ_nn hψ_int t c
  have h_expand :
      ∑ i, ∑ j, c i * c j * cosineKernel ψ (t i - t j)
        = ∫ u : ℝ, ∑ i, ∑ j, ((c i * c j * Real.cos ((t i - t j) * u)) * ψ u) := by
    calc
      ∑ i, ∑ j, c i * c j * cosineKernel ψ (t i - t j)
          = ∑ i, ∑ j, ∫ u : ℝ, ((c i * c j) * (Real.cos ((t i - t j) * u) * ψ u)) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              simp [cosineKernel, integral_const_mul, mul_assoc]
      _ = ∑ i, ∫ u : ℝ, ∑ j, ((c i * c j) * (Real.cos ((t i - t j) * u) * ψ u)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [← MeasureTheory.integral_finset_sum]
            intro j _
            simpa [mul_assoc] using integrable_cosine_kernel_term ψ hψ_int t c i j
      _ = ∫ u : ℝ, ∑ i, ∑ j, ((c i * c j) * (Real.cos ((t i - t j) * u) * ψ u)) := by
            rw [← MeasureTheory.integral_finset_sum]
            intro i _
            refine MeasureTheory.integrable_finset_sum _ ?_
            intro j _
            simpa [mul_assoc] using integrable_cosine_kernel_term ψ hψ_int t c i j
      _ = ∫ u : ℝ, ∑ i, ∑ j, ((c i * c j * Real.cos ((t i - t j) * u)) * ψ u) := by
            apply MeasureTheory.integral_congr_ae
            refine Filter.Eventually.of_forall ?_
            intro u
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            ring
  rw [h_expand]
  exact hbase

/-! ## 4. Nontriviality of finite exponential sums -/

private theorem iteratedDeriv_complex_exponential_sum_at_zero
    {n : ℕ} (lambda a : Fin n → ℂ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => ∑ i, a i * Complex.exp (lambda i * z)) 0 =
      ∑ i, a i * (lambda i) ^ k := by
  rw [iteratedDeriv_fun_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [iteratedDeriv_const_mul_field]
    simp [iteratedDeriv_cexp_const_mul]
  · intro i _
    fun_prop

private theorem coeff_eq_zero_of_complex_exponential_sum_eq_zero
    {n : ℕ} (lambda a : Fin n → ℂ)
    (hlambda_inj : Function.Injective lambda)
    (hzero : ∀ z : ℂ, (∑ i, a i * Complex.exp (lambda i * z)) = 0) :
    a = 0 := by
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hlambda_inj
  intro k
  have hk : iteratedDeriv (k : ℕ) (fun z : ℂ => ∑ i, a i * Complex.exp (lambda i * z)) 0 = 0 := by
    calc
      iteratedDeriv (k : ℕ) (fun z : ℂ => ∑ i, a i * Complex.exp (lambda i * z)) 0
          = iteratedDeriv (k : ℕ) (fun _ : ℂ => (0 : ℂ)) 0 := by
              congr 1
              ext z
              exact hzero z
      _ = 0 := by simp
  rw [iteratedDeriv_complex_exponential_sum_at_zero] at hk
  simpa using hk

private theorem coeff_eq_zero_of_complex_exponential_sum_eq_zero_on_real
    {n : ℕ} (lambda a : Fin n → ℂ)
    (hlambda_inj : Function.Injective lambda)
    (hzero_real : ∀ x : ℝ, (∑ i, a i * Complex.exp (lambda i * (x : ℂ))) = 0) :
    a = 0 := by
  let f : ℂ → ℂ := fun z => ∑ i, a i * Complex.exp (lambda i * z)
  have hf_analytic : AnalyticOnNhd ℂ f Set.univ := by
    refine Finset.analyticOnNhd_fun_sum _ ?_
    intro i _ z _
    fun_prop
  have hclosure : (0 : ℂ) ∈ closure ({z : ℂ | f z = 0} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((ε / 2 : ℝ) : ℂ), ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · simpa [f] using hzero_real (ε / 2)
      · norm_num [hε.ne']
    · have habs : |ε| = ε := abs_of_pos hε
      have hhalf : ε / 2 < ε := by nlinarith
      simpa [dist_eq_norm, Real.norm_eq_abs, habs, abs_of_pos (half_pos hε)] using hhalf
  have hEq : EqOn f 0 Set.univ :=
    hf_analytic.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ (by simp) hclosure
  have hzero : ∀ z : ℂ, f z = 0 := by
    intro z
    simpa [f] using hEq (by simp : z ∈ Set.univ)
  exact coeff_eq_zero_of_complex_exponential_sum_eq_zero lambda a hlambda_inj hzero

private theorem exists_complex_exponential_sum_ne_zero_on_real
    {n : ℕ} (lambda a : Fin n → ℂ)
    (hlambda_inj : Function.Injective lambda)
    (ha : a ≠ 0) :
    ∃ x : ℝ, (∑ i, a i * Complex.exp (lambda i * (x : ℂ))) ≠ 0 := by
  by_contra h
  push_neg at h
  exact ha (coeff_eq_zero_of_complex_exponential_sum_eq_zero_on_real lambda a hlambda_inj h)

private theorem injective_mul_I_of_injective_real
    {n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t) :
    Function.Injective (fun i => Complex.I * (t i : ℂ)) := by
  intro i j hij
  apply ht
  have hij' := congrArg (fun z : ℂ => -Complex.I * z) hij
  simpa [mul_assoc] using hij'

private theorem exists_real_exponential_sum_ne_zero_on_real
    {n : ℕ} (t : Fin n → ℝ) (c : Fin n → ℝ)
    (ht : Function.Injective t) (hc : c ≠ 0) :
    ∃ x : ℝ, (∑ i, ((c i : ℂ) * Complex.exp ((Complex.I * (t i : ℂ)) * (x : ℂ)))) ≠ 0 := by
  have hc_complex : (fun i => (c i : ℂ)) ≠ 0 := by
    intro h
    apply hc
    ext i
    have hi : ((c i : ℂ)) = 0 := by simpa using congrFun h i
    exact_mod_cast hi
  exact exists_complex_exponential_sum_ne_zero_on_real
    (fun i => Complex.I * (t i : ℂ))
    (fun i => (c i : ℂ))
    (injective_mul_I_of_injective_real ht)
    hc_complex

private theorem complex_exponential_sum_eq_cos_add_sin
    {n : ℕ} (t : Fin n → ℝ) (c : Fin n → ℝ) (x : ℝ) :
    (∑ i, ((c i : ℂ) * Complex.exp ((Complex.I * (t i : ℂ)) * (x : ℂ)))) =
      ↑(∑ i, c i * Real.cos (t i * x)) + ↑(∑ i, c i * Real.sin (t i * x)) * Complex.I := by
  calc
    (∑ i, ((c i : ℂ) * Complex.exp ((Complex.I * (t i : ℂ)) * (x : ℂ))))
        = ∑ i, (Complex.I * (((c i * Real.sin (t i * x) : ℝ) : ℂ)) +
            (((c i * Real.cos (t i * x) : ℝ) : ℂ))) := by
              apply Finset.sum_congr rfl
              intro i _
              have harg : ((Complex.I * (t i : ℂ)) * (x : ℂ)) = ((t i * x : ℝ) : ℂ) * Complex.I := by
                push_cast
                ring
              rw [harg, Complex.exp_ofReal_mul_I]
              calc
                (c i : ℂ) * (↑(Real.cos (t i * x)) + ↑(Real.sin (t i * x)) * Complex.I)
                    = (c i : ℂ) * ↑(Real.cos (t i * x)) +
                        (c i : ℂ) * (↑(Real.sin (t i * x)) * Complex.I) := by
                          rw [mul_add]
                _ = Complex.I * (((c i * Real.sin (t i * x) : ℝ) : ℂ)) +
                      (((c i * Real.cos (t i * x) : ℝ) : ℂ)) := by
                        rw [Complex.ext_iff]
                        constructor <;> simp [mul_comm, mul_left_comm, add_comm]
    _ = ↑(∑ i, c i * Real.cos (t i * x)) + ↑(∑ i, c i * Real.sin (t i * x)) * Complex.I := by
          rw [Finset.sum_add_distrib]
          rw [← Finset.mul_sum]
          simp
          ring

private theorem cosine_quadratic_form_eq_normSq_exponential_sum
    {n : ℕ} (t : Fin n → ℝ) (c : Fin n → ℝ) (x : ℝ) :
    (∑ i, c i * Real.cos (t i * x)) ^ 2 + (∑ i, c i * Real.sin (t i * x)) ^ 2 =
      Complex.normSq (∑ i, ((c i : ℂ) * Complex.exp ((Complex.I * (t i : ℂ)) * (x : ℂ)))) := by
  let A : ℝ := ∑ i, c i * Real.cos (t i * x)
  let B : ℝ := ∑ i, c i * Real.sin (t i * x)
  rw [complex_exponential_sum_eq_cos_add_sin t c x]
  change A ^ 2 + B ^ 2 = Complex.normSq ((A : ℂ) + (B : ℂ) * Complex.I)
  simp [Complex.normSq_apply]
  ring

private theorem cosine_quadratic_weight_pointwise
    (ψ : ℝ → ℝ) {n : ℕ} (t : Fin n → ℝ) (c : Fin n → ℝ) (u : ℝ) :
    (((∑ i, c i * Real.cos (t i * u)) ^ 2 +
        (∑ i, c i * Real.sin (t i * u)) ^ 2) * ψ u) =
      ∑ i, ∑ j, ((c i * c j * Real.cos ((t i - t j) * u)) * ψ u) := by
  calc
    (((∑ i, c i * Real.cos (t i * u)) ^ 2 +
        (∑ i, c i * Real.sin (t i * u)) ^ 2) * ψ u)
        = (∑ i, ∑ j, c i * c j * Real.cos ((t i - t j) * u)) * ψ u := by
            rw [← cosine_kernel_quadratic_form_pointwise]
  _ = ∑ i, ∑ j, ((c i * c j * Real.cos ((t i - t j) * u)) * ψ u) := by
      symm
      calc
      (∑ i, ∑ j, ((c i * c j * Real.cos ((t i - t j) * u)) * ψ u))
        = ∑ i, ((∑ j, c i * c j * Real.cos ((t i - t j) * u)) * ψ u) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_mul]
      _ = (∑ i, ∑ j, c i * c j * Real.cos ((t i - t j) * u)) * ψ u := by
          rw [← Finset.sum_mul]

private theorem integrable_cosine_quadratic_weight
    (ψ : ℝ → ℝ) (hψ_int : Integrable ψ)
    {n : ℕ} (t : Fin n → ℝ) (c : Fin n → ℝ) :
    Integrable
      (fun u : ℝ =>
        (((∑ i, c i * Real.cos (t i * u)) ^ 2 +
          (∑ i, c i * Real.sin (t i * u)) ^ 2) * ψ u)) := by
  have h_int_sum :
      Integrable
        (fun u : ℝ =>
          ∑ i, ∑ j, ((c i * c j * Real.cos ((t i - t j) * u)) * ψ u)) := by
    refine MeasureTheory.integrable_finset_sum _ ?_
    intro i _
    refine MeasureTheory.integrable_finset_sum _ ?_
    intro j _
    exact integrable_cosine_kernel_term ψ hψ_int t c i j
  refine h_int_sum.congr ?_
  refine Filter.Eventually.of_forall ?_
  intro u
  symm
  exact cosine_quadratic_weight_pointwise ψ t c u

/-- Strict positive definiteness of the cosine-kernel quadratic form for strictly positive weights. -/
theorem cosine_kernel_quadratic_form_integral_pos
    (ψ : ℝ → ℝ) (hψ_pos : ∀ u, 0 < ψ u) (hψ_int : Integrable ψ)
    {n : ℕ} (t : Fin n → ℝ) (c : Fin n → ℝ)
    (ht : Function.Injective t) (hc : c ≠ 0) :
    0 < ∫ u : ℝ, ∑ i, ∑ j, ((c i * c j * Real.cos ((t i - t j) * u)) * ψ u) := by
  let q : ℝ → ℝ := fun u =>
    (∑ i, c i * Real.cos (t i * u)) ^ 2 +
      (∑ i, c i * Real.sin (t i * u)) ^ 2
  obtain ⟨x₀, hx₀⟩ := exists_real_exponential_sum_ne_zero_on_real t c ht hc
  have hq_nonneg : ∀ u, 0 ≤ q u := by
    intro u
    dsimp [q]
    nlinarith [sq_nonneg (∑ i, c i * Real.cos (t i * u)),
      sq_nonneg (∑ i, c i * Real.sin (t i * u))]
  have hq_int : Integrable (fun u : ℝ => q u * ψ u) := by
    simpa [q] using integrable_cosine_quadratic_weight ψ hψ_int t c
  have hx₀_q_ne : q x₀ ≠ 0 := by
    intro hq0
    have hnorm :
        Complex.normSq (∑ i, ((c i : ℂ) * Complex.exp ((Complex.I * (t i : ℂ)) * (x₀ : ℂ)))) = 0 := by
      simpa [q] using (cosine_quadratic_form_eq_normSq_exponential_sum t c x₀).symm.trans hq0
    exact hx₀ (Complex.normSq_eq_zero.mp hnorm)
  have hx₀_q_pos : 0 < q x₀ := lt_of_le_of_ne (hq_nonneg x₀) (Ne.symm hx₀_q_ne)
  have hq_cont : Continuous q := by
    dsimp [q]
    fun_prop
  have hopen : IsOpen {u : ℝ | 0 < q u} := isOpen_Ioi.preimage hq_cont
  obtain ⟨a, b, hxIoo, habsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hx₀_q_pos)
  have ha : a < x₀ := hxIoo.1
  have hb : x₀ < b := hxIoo.2
  have hsubset : Ioo a b ⊆ Function.support (fun u : ℝ => q u * ψ u) := by
    intro u hu
    have hqu : 0 < q u := habsub hu
    exact mul_ne_zero (ne_of_gt hqu) (ne_of_gt (hψ_pos u))
  have hsupport_pos : 0 < volume (Function.support fun u : ℝ => q u * ψ u) := by
    have hIoo_pos : 0 < volume (Ioo a b) :=
      (Measure.measure_Ioo_pos (μ := volume)).mpr (lt_trans ha hb)
    exact lt_of_lt_of_le hIoo_pos (measure_mono hsubset)
  have hprod_nonneg : ∀ u, 0 ≤ q u * ψ u := by
    intro u
    exact mul_nonneg (hq_nonneg u) (hψ_pos u).le
  have hprod_pos : 0 < ∫ u : ℝ, q u * ψ u :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg hprod_nonneg hq_int).2 hsupport_pos
  have h_eq :
      (∫ u : ℝ, ∑ i, ∑ j, ((c i * c j * Real.cos ((t i - t j) * u)) * ψ u)) =
        ∫ u : ℝ, q u * ψ u := by
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro u
    simp [q, cosine_quadratic_weight_pointwise]
  rw [h_eq]
  exact hprod_pos

/-- Strict positive definiteness of the cosine kernel on distinct nodes. -/
theorem cosine_kernel_quadratic_form_pos
    (ψ : ℝ → ℝ) (hψ_pos : ∀ u, 0 < ψ u) (hψ_int : Integrable ψ)
    {n : ℕ} (t : Fin n → ℝ) (c : Fin n → ℝ)
    (ht : Function.Injective t) (hc : c ≠ 0) :
    0 < ∑ i, ∑ j, c i * c j * cosineKernel ψ (t i - t j) := by
  have hbase := cosine_kernel_quadratic_form_integral_pos ψ hψ_pos hψ_int t c ht hc
  have h_expand :
      ∑ i, ∑ j, c i * c j * cosineKernel ψ (t i - t j)
        = ∫ u : ℝ, ∑ i, ∑ j, ((c i * c j * Real.cos ((t i - t j) * u)) * ψ u) := by
    calc
      ∑ i, ∑ j, c i * c j * cosineKernel ψ (t i - t j)
          = ∑ i, ∑ j, ∫ u : ℝ, ((c i * c j) * (Real.cos ((t i - t j) * u) * ψ u)) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              simp [cosineKernel, integral_const_mul, mul_assoc]
      _ = ∑ i, ∫ u : ℝ, ∑ j, ((c i * c j) * (Real.cos ((t i - t j) * u) * ψ u)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [← MeasureTheory.integral_finset_sum]
            intro j _
            simpa [mul_assoc] using integrable_cosine_kernel_term ψ hψ_int t c i j
      _ = ∫ u : ℝ, ∑ i, ∑ j, ((c i * c j) * (Real.cos ((t i - t j) * u) * ψ u)) := by
            rw [← MeasureTheory.integral_finset_sum]
            intro i _
            refine MeasureTheory.integrable_finset_sum _ ?_
            intro j _
            simpa [mul_assoc] using integrable_cosine_kernel_term ψ hψ_int t c i j
      _ = ∫ u : ℝ, ∑ i, ∑ j, ((c i * c j * Real.cos ((t i - t j) * u)) * ψ u) := by
            apply MeasureTheory.integral_congr_ae
            refine Filter.Eventually.of_forall ?_
            intro u
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            ring
  rw [h_expand]
  exact hbase

end
