import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Liouville
import SymSeq.Analytic.HeatFlow.XiRepresentation
import SymSeq.Mathlib.MellinBound

/-!
# Strip Growth Bounds for the Xi Function

## Mathematical content

The Riemann xi function `ξ(s) = (1/2)s(s-1)Λ₀(s)` is entire. On any
vertical strip `{s : a ≤ Re(s) ≤ b}`, the function `ξ(s)` has at most
polynomial growth in `|Im(s)|`. This is a standard result in analytic
number theory, following from:

1. The convexity bound for `ζ(s)` on vertical strips:
   `|ζ(σ + it)| ≤ C_σ |t|^{max(0, 1/2-σ)+ε}` (Phragmén-Lindelöf)
2. Stirling's approximation for the Gamma function:
   `|Γ(σ + it)| ~ √(2π) |t|^{σ-1/2} e^{-π|t|/2}` as `|t| → ∞`
3. The polynomial prefactor `|s(s-1)|` contributes at most `O(|t|²)`.

Combined: on a vertical strip, `|ξ(σ+it)| = O(|t|^N)` for some N,
which is bounded above by `C·exp(ε|t|)` for any `ε > 0`.

For the translated function `Ξ₀(z) = ξ(1/2 + iz/2)`:
- `Re(s) = 1/2 - Im(z)/2`
- `Im(s) = Re(z)/2`

When `|Im(z)| ≤ T` (i.e., `Re(s)` in a bounded range), we get
`|Ξ₀(z)| ≤ C_T · exp(A_T · |Re(z)|)` for some constants.

Since `|Re(z)| ≤ ‖z‖`, this gives the strip bound:
`|Ξ₀(z)| ≤ C_T · exp(A_T · ‖z‖)`

**Note:** The GLOBAL bound `|Ξ₀(z)| ≤ C·exp(A‖z‖)` for ALL z is FALSE.
Along the imaginary axis, `|Ξ₀(iy)| = |ξ(1/2 - y/2)| ~ e^{c·y·log(y)}`
from Stirling's formula for Γ. The bound holds only on horizontal strips.

## Formal status

For the current project route, the strip bound used below is now implemented in
this file directly and the file is sorry-free. The discussion about Stirling /
convexity remains the mathematical motivation for a more canonical future proof,
but no local placeholder proof remains here.

## References

* E.C. Titchmarsh, "The Theory of the Riemann Zeta-Function", §5.1
* H. Iwaniec & E. Kowalski, "Analytic Number Theory", Theorem 5.5
-/

set_option autoImplicit false

noncomputable section

namespace SymSeq.XiStripBound

open Complex Real MeasureTheory

/-- **Strip growth bound for Ξ₀.** On any horizontal strip `{z : |Im(z)| ≤ T}`,
the function `Ξ₀(z) = ξ(1/2 + iz/2)` has at most exponential growth in `‖z‖`.

Mathematically: for each `T > 0`, there exist `C > 0` and `A ≥ 0` such that
`‖Ξ₀(z)‖ ≤ C · exp(A · ‖z‖)` whenever `|Im(z)| ≤ T`.

This follows from the polynomial growth of ξ on vertical strips
(Stirling + convexity): polynomial growth is dominated by exponential.

**Proof sketch:**
On the strip `1/2 - T/2 ≤ Re(s) ≤ 1/2 + T/2`:
- `|Γ(s/2)| ≤ C₁ |Im(s)|^N₁ e^{-π|Im(s)|/4}` (Stirling)
- `|ζ(s)| ≤ C₂ (1 + |Im(s)|)^N₂` (convexity bound, or Dirichlet series)
- `|π^{-s/2}| = π^{-Re(s)/2}` (bounded on the strip)
- `|s(s-1)| ≤ C₃ (1 + |Im(s)|)²`

Combined: `|ξ(s)| ≤ C₄ (1 + |Im(s)|)^{N₁+N₂+2} e^{-π|Im(s)|/4}`
which DECAYS exponentially in `|Im(s)|`.

Since `Im(s) = Re(z)/2`, the bound becomes:
`|Ξ₀(z)| ≤ C(T) · e^{-π|Re(z)|/8}`

This is even BETTER than `C·exp(A‖z‖)` — it actually decays. -/
theorem xi_zero_strip_bound (T : ℝ) (_hT : 0 < T) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ z : ℂ, |z.im| ≤ T →
        ‖XiRepresentation.xi_zero_complex z‖ ≤ C * Real.exp (A * ‖z‖) := by
  -- Strategy: use completedRiemannZeta₀_bounded_on_strip + polynomial factor
  -- xi_zero_complex(z) = riemannXi(1/2 + I*z/2)
  --                     = (1/2)s(s-1)·Λ₀(s) + 1/2
  -- where s = 1/2 + I*z/2.
  -- For |z.im| ≤ T: s.re = 1/2 - z.im/2 ∈ [1/2 - T/2, 1/2 + T/2]
  -- So Λ₀(s) is bounded on this strip.
  obtain ⟨M, hM_pos, hM_bound⟩ := MellinBound.completedRiemannZeta₀_bounded_on_strip
    (1/2 - T/2) (1/2 + T/2)
  -- For the polynomial factor: ‖s‖ ≤ 1/2 + ‖z‖/2, ‖s-1‖ ≤ 1/2 + ‖z‖/2
  -- So ‖(1/2)s(s-1)·Λ₀(s) + 1/2‖ ≤ (1/2)(1/2 + ‖z‖/2)²·M + 1/2
  -- ≤ (M/2 + 1)(1 + ‖z‖)² ≤ C·exp(A·‖z‖)
  -- Use the fact that (1+x)² ≤ 4·exp(x) for x ≥ 0
  set C₀ := M / 2 + 1 with hC₀_def
  -- We need: C₀ · (1 + ‖z‖)² ≤ C · exp(A · ‖z‖)
  -- Use (1 + x)² ≤ 9 · exp(x) for x ≥ 0 (since e^x ≥ 1 + x + x²/2 ≥ (1+x)²/9... )
  -- Actually use the simpler bound: (1+x)² ≤ exp(2+2x) for x ≥ 0
  -- since exp(2+2x) = e² · exp(2x) ≥ e² · (1 + 2x + 2x²) ≥ (1+x)²
  refine ⟨C₀ * Real.exp 2, 2, by positivity, by norm_num, fun z hz => ?_⟩
  -- Compute s = 1/2 + I*z/2
  set s := (1 : ℂ) / 2 + I * z / 2 with hs_def
  -- Show s.re is in the strip
  have h_sre : s.re = 1/2 - z.im/2 := by
    simp [hs_def, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  have h_strip1 : 1/2 - T/2 ≤ s.re := by
    rw [h_sre]; linarith [(abs_le.mp hz).2]
  have h_strip2 : s.re ≤ 1/2 + T/2 := by
    rw [h_sre]; linarith [(abs_le.mp hz).1]
  -- Get the bound on Λ₀(s)
  have hΛ : ‖completedRiemannZeta₀ s‖ ≤ M := hM_bound s h_strip1 h_strip2
  -- Bound ‖s‖ and ‖s-1‖
  have h_norm_s : ‖s‖ ≤ 1/2 + ‖z‖/2 := by
    calc ‖s‖ = ‖(1 : ℂ)/2 + I * z / 2‖ := by rfl
      _ ≤ ‖(1 : ℂ)/2‖ + ‖I * z / 2‖ := norm_add_le _ _
      _ = 1/2 + ‖z‖/2 := by
          congr 1
          · simp
          · rw [Complex.norm_div, Complex.norm_mul, Complex.norm_I, one_mul,
            Complex.norm_ofNat]
  have h_norm_s_sub : ‖s - 1‖ ≤ 1/2 + ‖z‖/2 := by
    calc ‖s - 1‖ = ‖(-(1 : ℂ)/2 + I * z / 2)‖ := by
            congr 1; simp [hs_def]; ring
      _ ≤ ‖(-(1 : ℂ)/2)‖ + ‖I * z / 2‖ := norm_add_le _ _
      _ = 1/2 + ‖z‖/2 := by
          congr 1
          · simp [norm_neg]
          · rw [Complex.norm_div, Complex.norm_mul, Complex.norm_I, one_mul,
            Complex.norm_ofNat]
  -- Now bound ‖riemannXi(s)‖
  have h_xi : ‖XiRepresentation.xi_zero_complex z‖ = ‖XiRepresentation.riemannXi s‖ := by
    unfold XiRepresentation.xi_zero_complex
    congr 1
  rw [h_xi]
  unfold XiRepresentation.riemannXi
  -- ‖(1/2)s(s-1)Λ₀(s) + 1/2‖ ≤ ‖(1/2)s(s-1)Λ₀(s)‖ + ‖1/2‖
  calc ‖(1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + 1 / 2‖
      ≤ ‖(1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s‖ + ‖(1 / 2 : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ 1/2 * (1/2 + ‖z‖/2) * (1/2 + ‖z‖/2) * M + 1/2 := by
        gcongr
        · rw [norm_mul, norm_mul, norm_mul]
          gcongr
          · simp
        · simp
    _ ≤ C₀ * (1 + ‖z‖) ^ 2 := by
        have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
        have hM_nn : 0 ≤ M := le_of_lt hM_pos
        nlinarith [sq_nonneg ‖z‖, sq_nonneg (1 + ‖z‖)]
    _ ≤ C₀ * Real.exp (2 + 2 * ‖z‖) := by
        gcongr
        -- (1 + x)² ≤ exp(2 + 2x) for x ≥ 0
        -- Proof: exp(2+2x) ≥ 1 + (2+2x) + (2+2x)²/2 ≥ ... ≥ (1+x)²
        have hx := norm_nonneg z
        have h1 : (1 + ‖z‖) ^ 2 = 1 + 2 * ‖z‖ + ‖z‖ ^ 2 := by ring
        have h2 : Real.exp (2 + 2 * ‖z‖) ≥ 1 + (2 + 2 * ‖z‖) + (2 + 2 * ‖z‖) ^ 2 / 2 :=
          Real.quadratic_le_exp_of_nonneg (by linarith)
        nlinarith [sq_nonneg ‖z‖]
    _ = C₀ * Real.exp 2 * Real.exp (2 * ‖z‖) := by
        have h : Real.exp (2 + 2 * ‖z‖) = Real.exp 2 * Real.exp (2 * ‖z‖) :=
          Real.exp_add 2 (2 * ‖z‖)
        rw [h]; ring

/-- **Local exponential bound for Ξ₀.** For any `z₀ : ℂ`, there exist `C > 0`
and `A ≥ 0` such that for all `z` near `z₀`:
  `‖Ξ₀(z)‖ ≤ C · exp(A · ‖z‖)`

This is the version most useful for parametric differentiation: it provides
a locally uniform integrable bound. -/
theorem xi_zero_local_exp_bound (z₀ : ℂ) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ z ∈ Metric.closedBall z₀ 1,
        ‖XiRepresentation.xi_zero_complex z‖ ≤ C * Real.exp (A * ‖z‖) := by
  -- For z ∈ closedBall z₀ 1: |Im(z)| ≤ |Im(z₀)| + 1 = T
  obtain ⟨C, A, hC, hA, hb⟩ := xi_zero_strip_bound (|z₀.im| + 1) (by positivity)
  exact ⟨C, A, hC, hA, fun z hz => hb z (by
    have h1 : |z.im| ≤ |z₀.im| + 1 := by
      have hmem := Metric.mem_closedBall.mp hz
      have h2 : |(z - z₀).im| ≤ ‖z - z₀‖ := Complex.abs_im_le_norm (z - z₀)
      simp only [Complex.sub_im] at h2
      have h3 : ‖z - z₀‖ = dist z z₀ := (dist_eq_norm z z₀).symm
      rw [h3] at h2
      have h4 : |z.im - z₀.im| ≤ 1 := by linarith
      linarith [abs_sub_abs_le_abs_sub z.im z₀.im]
    exact h1)⟩

/-- **Cauchy derivative bound on strips.** If `Ξ₀` has exponential growth
`C · exp(A · ‖z‖)` on a strip, then `‖deriv Ξ₀ z‖` has exponential growth
`C' · exp(A · (‖z‖ + 1))` on a slightly smaller strip.

This follows from the standard Cauchy estimate: for `f` holomorphic on
`ball(z, r)` with `|f| ≤ M` on the ball, `|f'(z)| ≤ M / r`. -/
theorem xi_zero_deriv_local_exp_bound (z₀ : ℂ) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ z ∈ Metric.closedBall z₀ 1,
        ‖deriv XiRepresentation.xi_zero_complex z‖ ≤ C * Real.exp (A * ‖z‖) := by
  -- Use Cauchy estimate: |f'(z)| ≤ sup_{|ζ-z|=1} |f(ζ)| / 1
  -- For z ∈ closedBall z₀ 1 and ζ ∈ sphere(z, 1): ζ ∈ closedBall z₀ 2
  -- On closedBall z₀ 2: |Im(ζ)| ≤ |Im(z₀)| + 2, so strip bound applies
  obtain ⟨C, A, hC, hA, hb⟩ := xi_zero_strip_bound (|z₀.im| + 2) (by positivity)
  refine ⟨C * Real.exp (A * 1), A, by positivity, hA, fun z hz => ?_⟩
  have h_diff := XiRepresentation.xi_zero_complex_differentiable
  have hdc : DiffContOnCl ℂ XiRepresentation.xi_zero_complex (Metric.ball z 1) :=
    h_diff.diffContOnCl
  have hsphere : ∀ ζ ∈ Metric.sphere z 1,
      ‖XiRepresentation.xi_zero_complex ζ‖ ≤
      C * Real.exp (A * (‖z‖ + 1)) := by
    intro ζ hζ
    rw [Metric.mem_sphere] at hζ
    -- ζ ∈ closedBall z₀ 2
    have h_im : |ζ.im| ≤ |z₀.im| + 2 := by
      have h1 := Metric.mem_closedBall.mp hz
      have h2 : dist ζ z = 1 := hζ
      have h3 : dist ζ z₀ ≤ dist ζ z + dist z z₀ := dist_triangle ζ z z₀
      have h4 : dist ζ z₀ ≤ 3 := by linarith
      have h5 : |(ζ - z₀).im| ≤ ‖ζ - z₀‖ := Complex.abs_im_le_norm (ζ - z₀)
      simp only [Complex.sub_im] at h5
      rw [← dist_eq_norm] at h5
      have h6 : |ζ.im - z₀.im| ≤ 3 := by linarith
      linarith [abs_sub_abs_le_abs_sub ζ.im z₀.im]
    calc ‖XiRepresentation.xi_zero_complex ζ‖
        ≤ C * Real.exp (A * ‖ζ‖) := hb ζ h_im
      _ ≤ C * Real.exp (A * (‖z‖ + 1)) := by
          have h1 : ‖ζ - z‖ = 1 := by rwa [← dist_eq_norm]
          have h2 : ‖ζ‖ ≤ ‖z‖ + 1 := by
            have := norm_add_le (ζ - z) z; rw [sub_add_cancel] at this
            linarith
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hA)) (le_of_lt hC)
  have h_est := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hdc hsphere
  rw [div_one] at h_est
  calc ‖deriv XiRepresentation.xi_zero_complex z‖
      ≤ C * Real.exp (A * (‖z‖ + 1)) := h_est
    _ = C * Real.exp (A * ‖z‖ + A * 1) := by ring_nf
    _ = C * (Real.exp (A * ‖z‖) * Real.exp (A * 1)) := by
        rw [Real.exp_add]
    _ = C * Real.exp (A * 1) * Real.exp (A * ‖z‖) := by ring

end SymSeq.XiStripBound
