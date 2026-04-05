import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Theta Boundary Cancellation

Proves the identity `∑_{n≥1} (1 - 4πn²) e^{-πn²} = -1/2`.

## Strategy

Define `F(t) = ∑_{n≥1} e^{-πn²t}` for `t > 0`. Then:
1. `F(1/t) = √t · F(t) + (√t - 1)/2` from the θ functional equation
2. Differentiate both sides at `t = 1` to get `F'(1) = -F(1)/4 - 1/8`
3. The target sum equals `F(1) + 4F'(1) = -1/2`
-/

open Real MeasureTheory Set Filter Topology Complex
open scoped Real

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 400000

-- ═══════════════════════════════════════════════════════════════════
-- § 1. The real theta summand and its derivative
-- ═══════════════════════════════════════════════════════════════════

/-- The summand `f_n(t) = exp(-π(n+1)²t)`. -/
def thetaSummand (n : ℕ) (t : ℝ) : ℝ := Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t)

/-- Derivative of the summand: `f_n'(t) = -π(n+1)² · exp(-π(n+1)²t)`. -/
def thetaSummand' (n : ℕ) (t : ℝ) : ℝ :=
  -Real.pi * (↑(n + 1) : ℝ) ^ 2 * Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * t)

theorem hasDerivAt_thetaSummand (n : ℕ) (t : ℝ) :
    HasDerivAt (thetaSummand n) (thetaSummand' n t) t := by
  unfold thetaSummand thetaSummand'
  set c := -Real.pi * (↑(n + 1) : ℝ) ^ 2
  -- f_n(t) = exp(c * t), so f_n'(t) = c * exp(c * t)
  have hd : HasDerivAt (fun t => c * t) c t := by
    simpa [mul_one] using hasDerivAt_id t |>.const_mul c
  exact hd.exp.congr_deriv (by ring)

-- ═══════════════════════════════════════════════════════════════════
-- § 2. Summability of the summand and its derivative
-- ═══════════════════════════════════════════════════════════════════

theorem summable_thetaSummand {t : ℝ} (ht : 0 < t) :
    Summable (fun n => thetaSummand n t) := by
  unfold thetaSummand
  -- exp(-π(n+1)²t) ≤ exp(-πt)^(n+1) since (n+1)² ≥ (n+1)
  have hrt : Real.exp (-Real.pi * t) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hgeom := (summable_geometric_of_lt_one (Real.exp_nonneg _) hrt).comp_injective
    Nat.succ_injective
  exact hgeom.of_nonneg_of_le (fun n => Real.exp_nonneg _) (fun n => by
    simp only [Function.comp_def, Nat.succ_eq_add_one]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp_of_le
    -- Goal: -π * ↑(n+1)^2 * t ≤ ↑(n+1) * (-π * t)
    have h1 : (1 : ℝ) ≤ (↑(n + 1) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have h2 : (↑(n + 1) : ℝ) ≤ (↑(n + 1) : ℝ) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_right (by positivity) h1
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpt : 0 ≤ Real.pi * t := le_of_lt (mul_pos hpi ht)
    -- h2 * hpt gives (n+1)*(πt) ≤ (n+1)^2*(πt), negate to get our goal
    have key := mul_le_mul_of_nonneg_right h2 hpt
    nlinarith [key])

theorem norm_thetaSummand'_le (n : ℕ) {t : ℝ} (ht : 1/2 ≤ t) :
    ‖thetaSummand' n t‖ ≤
    Real.pi * (↑(n + 1) : ℝ) ^ 2 * Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 / 2) := by
  unfold thetaSummand'
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  rw [abs_of_nonpos (neg_nonpos_of_nonneg (le_of_lt Real.pi_pos))]
  rw [neg_neg, abs_of_nonneg (sq_nonneg _)]
  rw [abs_of_nonneg (Real.exp_nonneg _)]
  gcongr
  -- goal after gcongr: -π(n+1)²t ≤ -π(n+1)²/2
  have h1 : (0 : ℝ) < Real.pi * (↑(n + 1) : ℝ) ^ 2 := by positivity
  have key := mul_le_mul_of_nonneg_left ht (le_of_lt h1)
  linarith [key]

theorem summable_thetaSummand'_bound :
    Summable (fun n : ℕ =>
      Real.pi * (↑(n + 1) : ℝ) ^ 2 * Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 / 2)) := by
  -- π(n+1)² exp(-π(n+1)²/2) ≤ π · (n+1)² · exp(-π/2)^(n+1) since (n+1)² ≥ (n+1)
  -- and ∑ n^2 · r^n converges for ‖r‖ < 1 by summable_pow_mul_geometric_of_norm_lt_one
  have hr : ‖Real.exp (-Real.pi / 2)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have h_geom := (summable_pow_mul_geometric_of_norm_lt_one 2 hr).comp_injective Nat.succ_injective
  have h_mul := h_geom.mul_left Real.pi
  -- h_mul : Summable (fun n => π * ((fun n => ↑n ^ 2 * r ^ n) ∘ Nat.succ) n)
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ h_mul
  intro n
  simp only [Function.comp_def, Nat.succ_eq_add_one]
  rw [mul_assoc]
  gcongr
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp_of_le
  -- Goal: -π * ↑(n+1)^2 / 2 ≤ ↑(n+1) * (-π / 2)
  have h1 : (1 : ℝ) ≤ (↑(n + 1) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have h2 : (↑(n + 1) : ℝ) ≤ (↑(n + 1) : ℝ) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right (by positivity) h1
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  have key := mul_le_mul_of_nonneg_right h2 hpi
  nlinarith [key]

-- ═══════════════════════════════════════════════════════════════════
-- § 3. The sum F(t) and its derivative
-- ═══════════════════════════════════════════════════════════════════

/-- `F(t) = ∑_{n≥1} exp(-πn²t)` (shifted index: sum over ℕ with n+1). -/
def thetaSum (t : ℝ) : ℝ := ∑' n, thetaSummand n t

/-- `F'(t) = ∑_{n≥1} -πn² exp(-πn²t)`. -/
def thetaSum' (t : ℝ) : ℝ := ∑' n, thetaSummand' n t

theorem hasDerivAt_thetaSum {t : ℝ} (ht : (1 : ℝ)/2 < t) :
    HasDerivAt thetaSum (thetaSum' t) t := by
  unfold thetaSum thetaSum'
  exact hasDerivAt_tsum_of_isPreconnected summable_thetaSummand'_bound
    isOpen_Ioi isPreconnected_Ioi
    (fun n y _ => hasDerivAt_thetaSummand n y)
    (fun n y hy => norm_thetaSummand'_le n (le_of_lt (mem_Ioi.mp hy)))
    (show (1 : ℝ) ∈ Set.Ioi (1/2) from mem_Ioi.mpr (by norm_num))
    (summable_thetaSummand (by linarith)) (mem_Ioi.mpr ht)

-- ═══════════════════════════════════════════════════════════════════
-- § 4. Functional equation: F(1/t) = √t · F(t) + (√t - 1)/2
-- ═══════════════════════════════════════════════════════════════════

/-- The real theta function satisfies the FE: `1 + 2F(1/t) = √t (1 + 2F(t))` for t > 0.
Equivalently, `F(1/t) = √t · F(t) + (√t - 1)/2`.

Proof: from `jacobiTheta₂_functional_equation 0 (I*t)`. -/
theorem thetaSum_functional_eq {t : ℝ} (ht : 0 < t) :
    thetaSum (1/t) = Real.sqrt t * thetaSum t + (Real.sqrt t - 1) / 2 := by
  -- Sufficient to show 1 + 2*F(1/t) = √t * (1 + 2*F(t))
  -- i.e. 1 + 2*thetaSum(1/t) = √t + 2*√t*thetaSum(t)
  suffices h : (1 : ℝ) + 2 * thetaSum (1 / t) = Real.sqrt t * (1 + 2 * thetaSum t) by linarith
  -- Connect thetaSum to jacobiTheta via hasSum_nat_jacobiTheta
  -- For τ = I*t with t > 0, im(τ) = t > 0
  set τ : ℂ := Complex.I * (t : ℂ) with hτ_def
  have hτ_im : 0 < τ.im := by
    simp [τ, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  -- The summand simplifies: π*I*(n+1)²*(I*t) = -π(n+1)²t
  have hterm : ∀ (n : ℕ), cexp (↑π * Complex.I * (↑↑n + 1) ^ 2 * τ) =
      (thetaSummand n t : ℂ) := by
    intro n; unfold thetaSummand
    rw [hτ_def, Complex.ofReal_exp]
    congr 1
    ring_nf; rw [Complex.I_sq]; push_cast; ring
  -- hasSum gives: ∑(thetaSummand n t : ℂ) = (θ(τ) - 1)/2
  have hs := hasSum_nat_jacobiTheta hτ_im
  have hs' : HasSum (fun n => (thetaSummand n t : ℂ)) ((jacobiTheta τ - 1) / 2) := by
    convert hs using 1; ext n; exact (hterm n).symm
  -- The sum is real, extract: thetaSum t = ((θ(τ) - 1)/2).re
  have hF_eq : (thetaSum t : ℂ) = (jacobiTheta τ - 1) / 2 := by
    have h1 := hs'.tsum_eq
    have h2 : (thetaSum t : ℂ) = ∑' n, ((thetaSummand n t : ℝ) : ℂ) := by
      simp [thetaSum, Complex.ofReal_tsum]
    rw [h2, h1]
  -- Similarly for τ' = I/t
  set τ' : ℂ := Complex.I * ((1/t : ℝ) : ℂ) with hτ'_def
  have hτ'_im : 0 < τ'.im := by
    simp [τ', Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    positivity
  have hterm' : ∀ (n : ℕ), cexp (↑π * Complex.I * (↑↑n + 1) ^ 2 * τ') =
      (thetaSummand n (1/t) : ℂ) := by
    intro n; unfold thetaSummand
    rw [hτ'_def, Complex.ofReal_exp]
    congr 1
    ring_nf; rw [Complex.I_sq]; push_cast; ring
  have hs'_tau := hasSum_nat_jacobiTheta hτ'_im
  have hs'2 : HasSum (fun n => (thetaSummand n (1/t) : ℂ)) ((jacobiTheta τ' - 1) / 2) := by
    convert hs'_tau using 1; ext n; exact (hterm' n).symm
  have hF'_eq : (thetaSum (1/t) : ℂ) = (jacobiTheta τ' - 1) / 2 := by
    have h1 := hs'2.tsum_eq
    have h2 : (thetaSum (1/t) : ℂ) = ∑' n, ((thetaSummand n (1/t) : ℝ) : ℂ) := by
      simp [thetaSum, Complex.ofReal_tsum]
    rw [h2, h1]
  -- Key: τ' = -1/τ
  have hτ'_eq : τ' = -1/τ := by
    simp only [hτ_def, hτ'_def]; field_simp
    ring_nf; rw [Complex.I_sq]; push_cast; ring
  -- FE: jacobiTheta₂_functional_equation 0 τ gives
  -- θ₂(0, τ) = 1/(-Iτ)^{1/2} * exp(0) * θ₂(0/τ, -1/τ)
  -- = 1/(-Iτ)^{1/2} * θ₂(0, -1/τ) = 1/(-Iτ)^{1/2} * θ(τ')
  -- So θ(τ') = (-Iτ)^{1/2} * θ(τ)
  have hFE := jacobiTheta₂_functional_equation 0 τ
  simp only [zero_pow two_ne_zero, mul_zero, zero_div,
    Complex.exp_zero, mul_one, ← jacobiTheta_eq_jacobiTheta₂] at hFE
  -- hFE : θ(τ) = 1/(-Iτ)^{1/2} * θ(-1/τ)
  -- So θ(-1/τ) = (-Iτ)^{1/2} * θ(τ)
  rw [← hτ'_eq] at hFE
  -- -I*τ = -I*I*t = t
  have h_neg_I_τ : -Complex.I * τ = (t : ℂ) := by
    rw [hτ_def]; ring_nf; rw [Complex.I_sq]; ring
  -- (t : ℂ)^{1/2} = √t as complex
  have h_cpow : ((t : ℝ) : ℂ) ^ (1/2 : ℂ) = ((Real.sqrt t : ℝ) : ℂ) := by
    have h12 : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by push_cast; norm_num
    rw [h12, ← Complex.ofReal_cpow (le_of_lt ht)]
    congr 1
    rw [Real.sqrt_eq_rpow]
  -- Combine: (-Iτ)^{1/2} = √t
  have h_sqrt_factor : (-Complex.I * τ) ^ (1/2 : ℂ) = ((Real.sqrt t : ℝ) : ℂ) := by
    rw [h_neg_I_τ, h_cpow]
  -- From hFE: θ(τ) = (1/√t) * θ(τ')
  -- So θ(τ') = √t * θ(τ)
  have hFE_real : jacobiTheta τ' = ((Real.sqrt t : ℝ) : ℂ) * jacobiTheta τ := by
    -- hFE : θ(τ) = 1/(-Iτ)^{1/2} * θ(τ')
    -- So θ(τ') = (-Iτ)^{1/2} * θ(τ) = √t * θ(τ)
    have h_ne : (-Complex.I * τ) ^ (1/2 : ℂ) ≠ 0 := by
      rw [h_sqrt_factor]
      exact_mod_cast Real.sqrt_ne_zero'.mpr ht
    have := hFE
    rw [div_mul_eq_mul_div, one_mul] at this
    -- this : θ(τ) = θ(τ') / (-Iτ)^{1/2}
    rw [eq_div_iff h_ne] at this
    -- this : θ(τ) * (-Iτ)^{1/2} = θ(τ')
    rw [← this, h_sqrt_factor, mul_comm]
  -- Now extract real parts: 1 + 2F(1/t) = √t * (1 + 2F(t))
  -- From hF'_eq: ↑(thetaSum(1/t)) = (θ(τ')-1)/2
  -- So ↑(1 + 2*thetaSum(1/t)) = θ(τ')
  -- From hF_eq: ↑(thetaSum(t)) = (θ(τ)-1)/2
  -- So ↑(1 + 2*thetaSum(t)) = θ(τ)
  -- Then θ(τ') = √t * θ(τ) gives us the result via complex congruence
  have h_lhs : (↑(1 + 2 * thetaSum (1/t)) : ℂ) = jacobiTheta τ' := by
    have h := hF'_eq
    push_cast
    linear_combination 2 * h
  have h_rhs : (↑(Real.sqrt t * (1 + 2 * thetaSum t)) : ℂ) =
      ↑(Real.sqrt t) * jacobiTheta τ := by
    have h := hF_eq
    push_cast
    linear_combination 2 * (↑(Real.sqrt t) : ℂ) * h
  exact_mod_cast show (↑(1 + 2 * thetaSum (1/t)) : ℂ) =
    ↑(Real.sqrt t * (1 + 2 * thetaSum t)) from by rw [h_lhs, h_rhs, hFE_real]

-- ═══════════════════════════════════════════════════════════════════
-- § 5. Differentiating the FE at t = 1
-- ═══════════════════════════════════════════════════════════════════

/-- Key derivative identity from the FE: `F'(1) = -F(1)/4 - 1/8`.

Proof: define `G(t) = F(1/t)` and `H(t) = √t·F(t) + (√t-1)/2`.
By FE, `G = H` near `t = 1`.
- `G'(1) = -F'(1)` (chain rule: `d/dt F(1/t) = -1/t² F'(1/t)`)
- `H'(1) = F(1)/2 + F'(1) + 1/4`
Setting equal: `-F'(1) = F(1)/2 + F'(1) + 1/4` → `F'(1) = -F(1)/4 - 1/8`. -/
theorem thetaSum_deriv_at_one :
    thetaSum' 1 = -thetaSum 1 / 4 - 1 / 8 := by
  -- Step 1: thetaSum has derivative thetaSum'(1) at t=1
  have hF : HasDerivAt thetaSum (thetaSum' 1) 1 :=
    hasDerivAt_thetaSum (by norm_num : (1 : ℝ)/2 < 1)
  -- Step 2: G(t) = thetaSum(1/t) has derivative via chain rule
  -- d/dt(1/t) = -(1/t²) at t=1 gives -1
  have h_inv : HasDerivAt (fun t : ℝ => t⁻¹) (-((1 : ℝ) ^ 2)⁻¹) (1 : ℝ) :=
    hasDerivAt_inv (one_ne_zero' ℝ)
  have h_inv' : HasDerivAt (fun t : ℝ => t⁻¹) (-1 : ℝ) (1 : ℝ) := by simpa using h_inv
  -- G'(1) = F'(1/1) * (-1) = -F'(1)
  -- But we need HasDerivAt for F at 1/1 = 1, which is hF
  have hG : HasDerivAt (thetaSum ∘ (fun t => t⁻¹)) (thetaSum' 1 * -1) 1 := by
    have h1 : (fun t : ℝ => t⁻¹) 1 = 1 := by simp
    have hF1 : HasDerivAt thetaSum (thetaSum' 1) ((fun t : ℝ => t⁻¹) 1) := by rw [h1]; exact hF
    exact hF1.comp (1 : ℝ) h_inv'
  -- Step 3: H(t) = √t * F(t) + (√t - 1)/2 has derivative at t=1
  -- H(t) = √t * F(t) + √t/2 - 1/2
  have h_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt t) (1 / (2 * Real.sqrt 1)) 1 :=
    hasDerivAt_sqrt one_ne_zero
  have h_sqrt' : HasDerivAt (fun t : ℝ => Real.sqrt t) (1/2) 1 := by
    have : (1 : ℝ) / (2 * Real.sqrt 1) = 1/2 := by simp [Real.sqrt_one]
    rwa [← this]
  -- √t * F(t) has derivative √'(1)*F(1) + √1*F'(1) = F(1)/2 + F'(1)
  have h_prod : HasDerivAt (fun t => Real.sqrt t * thetaSum t)
      (1/2 * thetaSum 1 + Real.sqrt 1 * thetaSum' 1) 1 :=
    h_sqrt'.mul hF
  -- √t/2 has derivative 1/2 * (1/2) = 1/4
  have h_half_sqrt : HasDerivAt (fun t => Real.sqrt t / 2) (1/2 / 2) 1 :=
    h_sqrt'.div_const 2
  -- -1/2 is constant, derivative 0
  -- H(t) = √t * F(t) + √t/2 - 1/2
  -- H'(1) = (F(1)/2 + F'(1)) + 1/4
  have hH : HasDerivAt (fun t => Real.sqrt t * thetaSum t + (Real.sqrt t - 1) / 2)
      (1/2 * thetaSum 1 + Real.sqrt 1 * thetaSum' 1 + 1/2/2) 1 := by
    have : (fun t => Real.sqrt t * thetaSum t + (Real.sqrt t - 1) / 2) =
        (fun t => Real.sqrt t * thetaSum t + (Real.sqrt t / 2 - 1/2)) := by
      ext t; ring
    rw [this]
    have h_const : HasDerivAt (fun _ : ℝ => (1 : ℝ)/2) 0 1 := hasDerivAt_const 1 (1/2)
    exact (h_prod.add (h_half_sqrt.sub h_const)).congr_deriv (by ring)
  -- Step 4: G = H on (0, ∞), so they have the same derivative at t=1
  have h_eq : (thetaSum ∘ (fun t => t⁻¹)) =ᶠ[nhds 1]
      (fun t => Real.sqrt t * thetaSum t + (Real.sqrt t - 1) / 2) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ioi 0, Ioi_mem_nhds one_pos, fun t ht => ?_⟩
    simp only [Function.comp_def, Set.mem_Ioi] at ht ⊢
    rw [inv_eq_one_div]
    exact thetaSum_functional_eq ht
  -- Transfer derivative: G has derivative = H's derivative at t=1
  have hG' := h_eq.hasDerivAt_iff.mpr hH
  -- Both hG and hG' give HasDerivAt for the same function, so derivatives are equal
  have h_unique := hG.unique hG'
  -- h_unique : thetaSum' 1 * -1 = 1/2 * thetaSum 1 + √1 * thetaSum' 1 + 1/2/2
  simp [Real.sqrt_one] at h_unique
  linarith

-- ═══════════════════════════════════════════════════════════════════
-- § 6. Main theorem: theta boundary cancellation
-- ═══════════════════════════════════════════════════════════════════

/-- Splitting lemma: the target sum = `F(1) + 4F'(1)`. -/
theorem target_eq_F_plus_4F' :
    ∑' (n : ℕ), ((1 - 4 * Real.pi * (↑(n+1) : ℝ)^2) *
      Real.exp (-Real.pi * (↑(n+1) : ℝ)^2)) =
    thetaSum 1 + 4 * thetaSum' 1 := by
  simp only [thetaSum, thetaSum', thetaSummand, thetaSummand']
  have hs1 : Summable (fun n : ℕ => Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * 1)) :=
    summable_thetaSummand one_pos
  have hs2 : Summable (fun n : ℕ =>
      -Real.pi * (↑(n + 1) : ℝ) ^ 2 * Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * 1)) := by
    apply (summable_thetaSummand'_bound).of_norm_bounded
    intro n
    exact norm_thetaSummand'_le n (by norm_num)
  rw [← tsum_mul_left, ← hs1.tsum_add (hs2.mul_left 4)]
  congr 1
  ext n
  simp only [mul_one]
  ring

/-- **Theta boundary cancellation.**
`∑_{n≥1} (1 − 4πn²) e^{−πn²} = −1/2`. -/
theorem theta_boundary_cancellation :
    ∑' (n : ℕ), ((1 - 4 * Real.pi * (↑(n+1) : ℝ)^2) *
      Real.exp (-Real.pi * (↑(n+1) : ℝ)^2)) = -1/2 := by
  rw [target_eq_F_plus_4F', thetaSum_deriv_at_one]
  ring

end
