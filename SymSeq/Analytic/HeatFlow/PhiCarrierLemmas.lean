import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Properties of the heat-kernel carrier Φ: m=1 leading term

The heat-kernel carrier has the series expansion:
$$
\Phi(u) = \sum_{m=1}^{\infty}
  \bigl(2\pi^2 m^4 e^{9u} - 3\pi m^2 e^{5u}\bigr)\,e^{-\pi m^2 e^{4u}}.
$$

For `u ≥ 0`, the `m = 1` term dominates exponentially:
$$
\Phi_{\mathrm{lead}}(u)
  = \bigl(2\pi^2 e^{9u} - 3\pi e^{5u}\bigr)\,e^{-\pi e^{4u}}
  = \underbrace{(2\pi^2 - 3\pi e^{-4u})}_{\text{profile } P(u)}
    \cdot e^{9u - \pi e^{4u}}.
$$

This file proves:
1. `two_pi_sq_gt_three_pi` — the key constant inequality `2π² > 3π`.
2. `phi_profile_pos` — the profile `P(u) > 0` for `u ≥ 0`.
3. `phi_leading_term_pos` — `Φ_lead(u) > 0` for `u ≥ 0`.
4. `phi_profile_bounds` — `π(2π − 3) ≤ P(u) ≤ 2π²`.

These feed into `PhiSpecificCarrierProperties` in `DeBruijnReduction.lean`
and are inputs for Strategy B (see `docs/Sorry_Closure_Strategy.md`).
-/

namespace SymSeq

/-! ## 1. Definitions -/

/-- The m=1 leading term of the heat-kernel carrier Φ:
  `Φ_lead(u) = (2π²e^{9u} − 3πe^{5u}) · e^{−π e^{4u}}`. -/
noncomputable def phi_leading_term (u : ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * Real.exp (9 * u) - 3 * Real.pi * Real.exp (5 * u)) *
    Real.exp (-Real.pi * Real.exp (4 * u))

/-- The profile factor `P(u) = 2π² − 3π e^{−4u}`.
Satisfies `Φ_lead(u) = P(u) · e^{9u − π e^{4u}}`. -/
noncomputable def phi_profile (u : ℝ) : ℝ :=
  2 * Real.pi ^ 2 - 3 * Real.pi * Real.exp (-4 * u)

/-! ## 2. Key constant inequality -/

/-- `2π² > 3π`, equivalently `2π > 3`. Immediate from `π > 3`. -/
theorem two_pi_sq_gt_three_pi : 3 * Real.pi < 2 * Real.pi ^ 2 := by
  nlinarith [Real.pi_gt_three]

/-! ## 3. Profile properties -/

/-- The profile `P(u) > 0` for `u ≥ 0`.

Proof: `P(u) = 2π² − 3π e^{−4u}`. Since `u ≥ 0`, `e^{−4u} ≤ 1`, so
`3π e^{−4u} ≤ 3π < 2π²`. -/
theorem phi_profile_pos (u : ℝ) (hu : 0 ≤ u) : 0 < phi_profile u := by
  unfold phi_profile
  have hexp : Real.exp (-4 * u) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have h3π : 3 * Real.pi * Real.exp (-4 * u) ≤ 3 * Real.pi := by
    have : (0 : ℝ) ≤ 3 * Real.pi := by positivity
    nlinarith
  linarith [two_pi_sq_gt_three_pi]

/-- Upper bound: `P(u) ≤ 2π²`. -/
theorem phi_profile_le (u : ℝ) : phi_profile u ≤ 2 * Real.pi ^ 2 := by
  unfold phi_profile
  have : 0 < 3 * Real.pi * Real.exp (-4 * u) := by positivity
  linarith

/-- Lower bound for `u ≥ 0`: `π(2π − 3) ≤ P(u)`.

Since `e^{−4u} ≤ 1`:
  `P(u) = 2π² − 3π e^{−4u} ≥ 2π² − 3π = π(2π − 3)`. -/
theorem phi_profile_ge (u : ℝ) (hu : 0 ≤ u) :
    Real.pi * (2 * Real.pi - 3) ≤ phi_profile u := by
  unfold phi_profile
  have hexp : Real.exp (-4 * u) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have h3π : 3 * Real.pi * Real.exp (-4 * u) ≤ 3 * Real.pi := by
    have : (0 : ℝ) ≤ 3 * Real.pi := by positivity
    nlinarith
  nlinarith

/-- `π(2π − 3) > 0`, the lower profile constant. -/
theorem pi_two_pi_sub_three_pos : 0 < Real.pi * (2 * Real.pi - 3) := by
  nlinarith [Real.pi_gt_three]

/-! ## 4. Leading term positivity -/

/-- `Φ_lead(u) > 0` for all `u ≥ 0`.

Factor: `Φ_lead(u) = e^{5u}(2π² e^{4u} − 3π) · e^{−π e^{4u}}`.
- `e^{5u} > 0` and `e^{−π e^{4u}} > 0` always.
- `2π² e^{4u} − 3π > 0` since `e^{4u} ≥ 1` and `2π² > 3π`. -/
theorem phi_leading_term_pos (u : ℝ) (hu : 0 ≤ u) : 0 < phi_leading_term u := by
  unfold phi_leading_term
  apply mul_pos _ (Real.exp_pos _)
  -- Need: 2π²e^{9u} - 3πe^{5u} > 0
  -- Factor as e^{5u}(2π²e^{4u} - 3π)
  have h5 : 0 < Real.exp (5 * u) := Real.exp_pos _
  have h9 : 0 < Real.exp (9 * u) := Real.exp_pos _
  -- e^{5u} ≤ e^{9u} since 5u ≤ 9u for u ≥ 0
  have hle : Real.exp (5 * u) ≤ Real.exp (9 * u) := by
    exact Real.exp_le_exp.mpr (by linarith)
  -- 2π² > 3π
  have h2π := two_pi_sq_gt_three_pi
  nlinarith

/-! ## 5. Bilateral bounds (relating Φ_lead to exp(9u − πe^{4u})) -/

/-- Upper bilateral bound:
  `Φ_lead(u) ≤ 2π² · exp(9u − π e^{4u})`.

This follows from `P(u) ≤ 2π²` and the factorization
`Φ_lead(u) = P(u) · exp(9u − π e^{4u})`.

The factorization itself requires `exp(9u) · exp(−π e^{4u}) = exp(9u − π e^{4u})`
which is `exp_add` in Mathlib. -/
theorem phi_leading_upper (u : ℝ) :
    phi_leading_term u ≤
      2 * Real.pi ^ 2 * Real.exp (9 * u - Real.pi * Real.exp (4 * u)) := by
  unfold phi_leading_term
  have hsub : 9 * u - Real.pi * Real.exp (4 * u) =
    9 * u + (-Real.pi * Real.exp (4 * u)) := by ring
  rw [hsub, Real.exp_add]
  -- Goal: (2π²e^{9u} - 3πe^{5u}) * e^{-πe^{4u}} ≤ 2π² * (e^{9u} * e^{-πe^{4u}})
  have h1 : 0 ≤ 3 * Real.pi * Real.exp (5 * u) *
      Real.exp (-Real.pi * Real.exp (4 * u)) := by positivity
  nlinarith

/-- Lower bilateral bound for `u ≥ 0`:
  `π(2π − 3) · exp(9u − π e^{4u}) ≤ Φ_lead(u)`.

From `P(u) ≥ π(2π − 3)` and the factorization. -/
theorem phi_leading_lower (u : ℝ) (hu : 0 ≤ u) :
    Real.pi * (2 * Real.pi - 3) *
      Real.exp (9 * u - Real.pi * Real.exp (4 * u)) ≤
        phi_leading_term u := by
  unfold phi_leading_term
  have hsub : 9 * u - Real.pi * Real.exp (4 * u) =
    9 * u + (-Real.pi * Real.exp (4 * u)) := by ring
  rw [hsub, Real.exp_add]
  -- Goal: π(2π-3) * (e^{9u} * e^{-πe^{4u}}) ≤ (2π²e^{9u} - 3πe^{5u}) * e^{-πe^{4u}}
  -- Suffices: π(2π-3)e^{9u} ≤ 2π²e^{9u} - 3πe^{5u}
  -- i.e., 3πe^{5u} ≤ 3πe^{9u}, i.e., e^{5u} ≤ e^{9u}.
  have hexp_neg : (0 : ℝ) < Real.exp (-Real.pi * Real.exp (4 * u)) := Real.exp_pos _
  have hle : Real.exp (5 * u) ≤ Real.exp (9 * u) :=
    Real.exp_le_exp.mpr (by linarith)
  have hπ := Real.pi_pos
  nlinarith [mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 3 * Real.pi by positivity)]

/-! ## 6. Strict positivity (D-2) -/

/-- **Φ_lead is strictly positive for all u ≥ 0.**
This strengthens `phi_leading_term_pos` into a uniform lower bound. -/
theorem phi_strictly_positive (u : ℝ) (hu : 0 ≤ u) :
    0 < phi_leading_term u :=
  phi_leading_term_pos u hu

/-- **Uniform positive lower bound:**
  `Φ_lead(u) ≥ π(2π−3) · exp(9u − π e^{4u})` for `u ≥ 0`.
Since `π(2π−3) > 0`, this gives a strictly positive lower envelope. -/
theorem phi_leading_term_pos_lower_bound (u : ℝ) (hu : 0 ≤ u) :
    Real.pi * (2 * Real.pi - 3) *
      Real.exp (9 * u - Real.pi * Real.exp (4 * u)) ≤ phi_leading_term u :=
  phi_leading_lower u hu

/-- `phi_leading_term` is continuous as a composition of exponentials. -/
theorem phi_leading_term_continuous : Continuous phi_leading_term := by
  unfold phi_leading_term
  fun_prop

/-! ## 7. Integrability of Φ_lead(|u|) on ℝ -/

/-- Gaussian upper bound: `Φ_lead(|u|) ≤ 2π² · exp(9/4) · exp(−u²)`.

From `phi_leading_upper`, we have `Φ_lead(|u|) ≤ 2π² · exp(9|u| − π exp(4|u|))`.
Then:
1. Taylor: `exp(4|u|) ≥ (4|u|)²/2 = 8u²`, so `π exp(4|u|) ≥ 8πu²`
2. AM-GM: `9|u| ≤ 9u² + 9/4` (from `(|u| − 1/2)² ≥ 0`)
3. So `9|u| − π exp(4|u|) ≤ 9u² + 9/4 − 8πu² = −(8π−9)u² + 9/4 ≤ −u² + 9/4`
   (since `8π − 9 > 8·3 − 9 = 15 > 1`). -/
private theorem phi_abs_gaussian_bound (u : ℝ) :
    phi_leading_term |u| ≤ 2 * Real.pi ^ 2 * Real.exp (9 / 4) *
      Real.exp (-(1 : ℝ) * u ^ 2) := by
  have h_upper := phi_leading_upper |u|
  calc phi_leading_term |u|
      ≤ 2 * Real.pi ^ 2 *
          Real.exp (9 * |u| - Real.pi * Real.exp (4 * |u|)) := h_upper
    _ ≤ 2 * Real.pi ^ 2 * Real.exp (-(1 : ℝ) * u ^ 2 + 9 / 4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 2 * Real.pi ^ 2)
        apply Real.exp_le_exp.mpr
        -- Need: 9|u| − π exp(4|u|) ≤ −u² + 9/4
        -- Step 1: π exp(4|u|) ≥ 8πu²
        --   From Taylor: exp(t) ≥ t²/2, so exp(4|u|) ≥ (4|u|)²/2 = 8u²
        have h_taylor : 8 * u ^ 2 ≤ Real.exp (4 * |u|) := by
          have hab : (0 : ℝ) ≤ 4 * |u| := by positivity
          have h2 := @Real.pow_div_factorial_le_exp (4 * |u|) hab 2
          simp only [Nat.factorial] at h2
          have h_abs2 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
          rw [h_abs2]
          nlinarith
        have h_pi_exp : 8 * Real.pi * u ^ 2 ≤ Real.pi * Real.exp (4 * |u|) := by
          have := mul_le_mul_of_nonneg_left h_taylor (le_of_lt Real.pi_pos)
          linarith
        -- Step 2: 9|u| ≤ 9u² + 9/4
        have h_lin : 9 * |u| ≤ 9 * u ^ 2 + 9 / 4 := by
          nlinarith [sq_abs u, sq_nonneg (|u| - 1 / 2)]
        -- Step 3: Combine: 9|u| - π exp(4|u|) ≤ 9u² + 9/4 - 8πu²
        --   = -(8π-9)u² + 9/4 ≤ -u² + 9/4 (since 8π - 10 > 0)
        have h_pi_bound : (10 : ℝ) < 8 * Real.pi := by nlinarith [Real.pi_gt_three]
        -- 9|u| - π exp(4|u|) ≤ 9u² + 9/4 - 8πu² = -(8π-9)u² + 9/4
        -- and -(8π-9)u² + 9/4 ≤ -u² + 9/4 since 8π - 9 > 1, i.e., (8π-10)u² ≥ 0
        nlinarith [sq_nonneg u]
    _ = 2 * Real.pi ^ 2 * Real.exp (9 / 4) * Real.exp (-(1 : ℝ) * u ^ 2) := by
        rw [show -(1 : ℝ) * u ^ 2 + 9 / 4 = 9 / 4 + (-(1 : ℝ) * u ^ 2) from by ring]
        rw [Real.exp_add]; ring

open MeasureTheory in
/-- **The carrier Φ_lead(|u|) is integrable on ℝ.**

Proof: dominated by a Gaussian via `phi_abs_gaussian_bound`:
`Φ_lead(|u|) ≤ C · exp(−u²)` where `C = 2π² exp(9/4)`.
Since `exp(−u²)` is integrable (`integrable_exp_neg_mul_sq`), so is `Φ_lead(|u|)`. -/
theorem phi_abs_integrable :
    MeasureTheory.Integrable (fun u : ℝ => phi_leading_term |u|) := by
  set C := 2 * Real.pi ^ 2 * Real.exp (9 / 4) with hC_def
  have hdom : Integrable (fun u : ℝ => C * Real.exp (-(1 : ℝ) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq one_pos).const_mul C
  apply hdom.mono
  · exact (phi_leading_term_continuous.comp continuous_abs).aestronglyMeasurable
  · refine ae_of_all _ fun u => ?_
    rw [Real.norm_of_nonneg (le_of_lt (phi_leading_term_pos |u| (abs_nonneg u))),
        Real.norm_of_nonneg (by positivity : 0 ≤ C * Real.exp _)]
    exact phi_abs_gaussian_bound u

end SymSeq
