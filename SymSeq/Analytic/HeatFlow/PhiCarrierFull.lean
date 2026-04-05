import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import SymSeq.Analytic.HeatFlow.PhiCarrierLemmas

/-!
# Full Jacobi Theta Carrier Function

The Riemann xi function on the critical line has the cosine integral
representation:

  `ξ(1/2 + iτ/2) = ∫_ℝ cos(τu) · Φ(|u|) du`

where `Φ(u)` is the *full* Jacobi theta carrier summing over ALL
positive integers, not just the leading term m=1.

## Definition

  `Φ(u) = 4 · Σ_{n=1}^∞ (2π²n⁴e^{9u} − 3πn²e^{5u}) · e^{−πn²e^{4u}}`

The factor 4 arises from the one-sided → two-sided integral conversion
(factor 1/2) combined with the Mellin computation (factor 8).

## Properties

* `phi_carrier_pos` — strict positivity for u ≥ 0
* `phi_carrier_integrable` — integrability of Φ(|u|) on ℝ
* `phi_carrier_nonneg` — nonnegativity for u ≥ 0
* `phi_carrier_ne_zero` — not identically zero

## Relationship to phi_leading_term

  `phi_leading_term(u)` is the n=1 summand (without the factor 4):
  `phi_leading_term(u) = (2π²e^{9u} − 3πe^{5u}) · e^{−πe^{4u}}`

The full carrier satisfies `Φ(u) ≥ 4 · phi_leading_term(u)` for u ≥ 0.

## References

* Edwards, Riemann's Zeta Function, Ch. 1, eq. (11)
* de Bruijn, Duke Math. J. 17 (1950), §2, eq. (2.3)
-/

namespace SymSeq

open Real MeasureTheory

/-! ## 1. The n-th term of the Jacobi theta carrier -/

/-- The n-th term of the Jacobi theta carrier (for n ≥ 1):
  `φ_n(u) = (2π²n⁴e^{9u} − 3πn²e^{5u}) · e^{−πn²e^{4u}}` -/
noncomputable def phi_term (n : ℕ) (u : ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u) -
   3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u)) *
    Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * u))

/-- The n=1 term of phi_term equals phi_leading_term. -/
theorem phi_term_one (u : ℝ) : phi_term 1 u = phi_leading_term u := by
  unfold phi_term phi_leading_term
  simp [Nat.cast_one]

/-- Each term is positive for n ≥ 1 and u ≥ 0. -/
theorem phi_term_pos {n : ℕ} (hn : 1 ≤ n) (u : ℝ) (hu : 0 ≤ u) :
    0 < phi_term n u := by
  unfold phi_term
  apply mul_pos _ (Real.exp_pos _)
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2π := two_pi_sq_gt_three_pi
  -- We show: 2π²n⁴exp(9u) - 3πn²exp(5u) > 0
  -- Strategy: 2π²n⁴exp(9u) ≥ 2π²n²exp(5u) > 3πn²exp(5u)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have h4 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by nlinarith
  have hexp : Real.exp (5 * u) ≤ Real.exp (9 * u) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpos : 0 < (n : ℝ) ^ 2 * Real.exp (5 * u) := by positivity
  -- Chain: 3πn²exp(5u) < 2π²n²exp(5u) ≤ 2π²n⁴exp(9u)
  have step1 : 3 * π * ((n : ℝ) ^ 2 * Real.exp (5 * u)) <
      2 * π ^ 2 * ((n : ℝ) ^ 2 * Real.exp (5 * u)) := by nlinarith
  have step2 : (n : ℝ) ^ 2 * Real.exp (5 * u) ≤
      (n : ℝ) ^ 4 * Real.exp (9 * u) := by
    apply mul_le_mul h4 hexp (by positivity) (by positivity)
  have step3 : 2 * π ^ 2 * ((n : ℝ) ^ 2 * Real.exp (5 * u)) ≤
      2 * π ^ 2 * ((n : ℝ) ^ 4 * Real.exp (9 * u)) := by
    apply mul_le_mul_of_nonneg_left step2 (by positivity)
  -- Now combine: the goal is 2π²n⁴exp(9u) - 3πn²exp(5u) > 0
  ring_nf at step1 step3 ⊢
  linarith

/-- Each term is nonneg for n ≥ 1 and u ≥ 0. -/
theorem phi_term_nonneg {n : ℕ} (hn : 1 ≤ n) (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ phi_term n u :=
  le_of_lt (phi_term_pos hn u hu)

set_option maxHeartbeats 400000 in
/-- Each term is bounded by a multiple of n⁴ · exp(-π·n·e^{4u}) which
    gives summability via comparison with `summable_pow_mul_exp_neg_nat_mul`. -/
theorem phi_term_summable (u : ℝ) :
    Summable (fun n => phi_term (n + 1) u) := by
  -- Bound: |phi_term (n+1) u| ≤ C · (n+1)⁴ · exp(-π(n+1)e^{4u})
  -- because n² ≥ n, so e^{-πn²δ} ≤ e^{-πnδ}
  -- The bound (n+1)⁴ · exp(-r(n+1)) is summable by summable_pow_mul_exp_neg_nat_mul
  set δ := Real.exp (4 * u)
  set C : ℝ := (2 * Real.pi ^ 2 * Real.exp (9 * u) + 3 * Real.pi * Real.exp (5 * u))
  have hπδ : 0 < Real.pi * δ := by positivity
  -- Comparison: (n+1)^4 * exp(-π*δ*(n+1)) is summable
  have hg : Summable (fun n : ℕ => (n + 1 : ℝ) ^ 4 * Real.exp (-(Real.pi * δ) * (n + 1))) := by
    have h0 := summable_pow_mul_exp_neg_nat_mul 4 hπδ
    -- Shift: fun n => (n+1)^4 * exp(-c*(n+1)) is summable
    -- because it's a tail of fun n => n^4 * exp(-c*n)
    have : (fun n : ℕ => (n + 1 : ℝ) ^ 4 * Real.exp (-(Real.pi * δ) * (↑n + 1))) =
        (fun n : ℕ => (n : ℝ) ^ 4 * Real.exp (-(Real.pi * δ) * ↑n)) ∘ (· + 1) := by
      ext n; simp [Function.comp]
    rw [this]
    exact h0.comp_injective (fun a b hab => by omega)
  apply (hg.mul_left C).of_norm_bounded
  intro n
  rw [Real.norm_eq_abs]
  -- Arithmetic facts about (n+1 : ℝ)
  have hm : (1 : ℝ) ≤ (↑(n + 1) : ℝ) := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    simp only [Nat.cast_add, Nat.cast_one]; linarith
  have hm_pos : (0 : ℝ) < (↑(n + 1) : ℝ) := by linarith
  -- (n+1)² ≥ (n+1) since (n+1) ≥ 1
  have hm2 : (↑(n + 1) : ℝ) ^ 2 ≥ (↑(n + 1) : ℝ) := by nlinarith
  -- (n+1)⁴ ≥ (n+1)² since (n+1) ≥ 1
  have hm4 : (↑(n + 1) : ℝ) ^ 4 ≥ (↑(n + 1) : ℝ) ^ 2 := by nlinarith
  -- exp bound: exp(-π(n+1)²δ) ≤ exp(-πδ(n+1)) since (n+1)² ≥ (n+1)
  have hexp_le : Real.exp (-Real.pi * (↑(n + 1) : ℝ) ^ 2 * δ) ≤
      Real.exp (-(Real.pi * δ) * (↑(n + 1) : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  -- Polynomial bound: |2π²m⁴e^{9u} - 3πm²e^{5u}| ≤ C·m⁴
  have hpoly : |2 * π ^ 2 * (↑(n + 1) : ℝ) ^ 4 * exp (9 * u) -
      3 * π * (↑(n + 1) : ℝ) ^ 2 * exp (5 * u)| ≤
      C * (↑(n + 1) : ℝ) ^ 4 := by
    rw [abs_le]
    constructor
    · have : 0 ≤ 2 * π ^ 2 * (↑(n + 1) : ℝ) ^ 4 * exp (9 * u) := by positivity
      have : 0 ≤ 3 * π * (↑(n + 1) : ℝ) ^ 2 * exp (5 * u) := by positivity
      nlinarith
    · have : 0 ≤ 3 * π * (↑(n + 1) : ℝ) ^ 2 * exp (5 * u) := by positivity
      -- 2π²m⁴e^{9u} ≤ (2π²e^{9u} + 3πe^{5u})m⁴ = Cm⁴
      have : 0 ≤ 3 * π * exp (5 * u) * (↑(n + 1) : ℝ) ^ 4 := by positivity
      nlinarith
  -- Main bound
  unfold phi_term
  rw [abs_mul, abs_of_pos (exp_pos _)]
  calc |2 * π ^ 2 * (↑(n + 1) : ℝ) ^ 4 * exp (9 * u) -
        3 * π * (↑(n + 1) : ℝ) ^ 2 * exp (5 * u)| *
      exp (-π * (↑(n + 1) : ℝ) ^ 2 * exp (4 * u))
      ≤ (C * (↑(n + 1) : ℝ) ^ 4) * exp (-(π * δ) * (↑(n + 1) : ℝ)) :=
        mul_le_mul hpoly hexp_le (exp_pos _).le (by positivity)
    _ = C * ((↑(n + 1) : ℝ) ^ 4 * exp (-(π * δ) * (↑(n + 1) : ℝ))) := by ring
    _ = C * ((↑n + 1 : ℝ) ^ 4 * exp (-(π * δ) * (↑n + 1 : ℝ))) := by
        push_cast; ring_nf

/-! ## 2. The full Jacobi theta carrier -/

/-- The full Jacobi theta carrier:
  `Φ(u) = 4 · Σ_{n=1}^∞ φ_n(u)`
  where `φ_n(u) = (2π²n⁴e^{9u} − 3πn²e^{5u}) · e^{−πn²e^{4u}}` -/
noncomputable def phi_carrier (u : ℝ) : ℝ :=
  4 * ∑' (n : ℕ), phi_term (n + 1) u

/-! ## 3. Properties of the full carrier -/

/-- The full carrier is nonneg for u ≥ 0. -/
theorem phi_carrier_nonneg (u : ℝ) (hu : 0 ≤ u) : 0 ≤ phi_carrier u := by
  unfold phi_carrier
  apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
  exact tsum_nonneg fun n => phi_term_nonneg (Nat.succ_le_succ (Nat.zero_le n)) u hu

/--
The full Jacobi theta carrier is strictly positive for `u ≥ 0`.

The proof isolates the leading `n = 1` summand, which is already strictly
positive, and compares it against the full nonnegative series.
-/
theorem phi_carrier_pos (u : ℝ) (hu : 0 ≤ u) : 0 < phi_carrier u := by
  unfold phi_carrier
  apply mul_pos (by norm_num : (0 : ℝ) < 4)
  -- The tsum is ≥ the n=0 term (which is phi_term 1 u > 0)
  have hsumm : Summable (fun n => phi_term (n + 1) u) := phi_term_summable u
  calc (0 : ℝ) < phi_term 1 u := phi_term_pos le_rfl u hu
    _ = phi_term (0 + 1) u := by norm_num
    _ ≤ ∑' (n : ℕ), phi_term (n + 1) u :=
        hsumm.le_tsum 0 (fun j hj =>
          phi_term_nonneg (Nat.succ_le_succ (Nat.zero_le j)) u hu)

/-- There exists u where Φ(u) > 0. -/
theorem phi_carrier_exists_pos : ∃ u : ℝ, 0 < phi_carrier u :=
  ⟨0, phi_carrier_pos 0 le_rfl⟩

/-- Upper bound on phi_term: for u ≥ 0 and n ≥ 0,
    `phi_term(n+1, u) ≤ 2π²(n+1)⁴ · exp(-πn) · exp(9u − πe^{4u})`.
  Key: factor exp(-π(n+1)²e^{4u}) = exp(-πe^{4u}) · exp(-π·n(n+2)·e^{4u})
  and use e^{4u} ≥ 1 so exp(-πn(n+2)e^{4u}) ≤ exp(-πn(n+2)) ≤ exp(-πn). -/
private theorem phi_term_upper_bound (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    phi_term (n + 1) u ≤
      2 * π ^ 2 * (↑(n + 1) : ℝ) ^ 4 * exp (-π * ↑n) *
        exp (9 * u - π * exp (4 * u)) := by
  unfold phi_term
  -- Step 1: Drop the subtracted part: a - b ≤ a for b ≥ 0
  have hpoly_le : 2 * π ^ 2 * (↑(n + 1) : ℝ) ^ 4 * exp (9 * u) -
      3 * π * (↑(n + 1) : ℝ) ^ 2 * exp (5 * u) ≤
      2 * π ^ 2 * (↑(n + 1) : ℝ) ^ 4 * exp (9 * u) := by
    linarith [show 0 ≤ 3 * π * (↑(n + 1) : ℝ) ^ 2 * exp (5 * u) from by positivity]
  -- Step 2: Exponential inequality: (n+1)²e^{4u} ≥ n + e^{4u}
  --   so exp(-π(n+1)²e^{4u}) ≤ exp(-πn) · exp(-πe^{4u})
  have he : (1 : ℝ) ≤ exp (4 * u) := by
    rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
  have hn_cast : (0 : ℝ) ≤ (↑n : ℝ) := Nat.cast_nonneg n
  -- Key: n + e^{4u} ≤ (n+1)² · e^{4u}
  -- Since (n+1)² = n²+2n+1, and (n²+2n+1)e^{4u} = (n²+2n)e^{4u} + e^{4u}
  -- and (n²+2n)e^{4u} ≥ n²+2n ≥ n  (since n²+n ≥ 0 and e^{4u} ≥ 1)
  have hexp_ineq : (↑n : ℝ) + exp (4 * u) ≤
      ((↑n : ℝ) ^ 2 + 2 * ↑n + 1) * exp (4 * u) := by
    have h1 : (↑n : ℝ) ≤ ((↑n : ℝ) ^ 2 + 2 * ↑n) * exp (4 * u) := by
      have h2 : (↑n : ℝ) ≤ (↑n : ℝ) ^ 2 + 2 * ↑n := by nlinarith
      calc (↑n : ℝ) ≤ (↑n : ℝ) ^ 2 + 2 * ↑n := h2
        _ = ((↑n : ℝ) ^ 2 + 2 * ↑n) * 1 := by ring
        _ ≤ ((↑n : ℝ) ^ 2 + 2 * ↑n) * exp (4 * u) :=
            mul_le_mul_of_nonneg_left he (by nlinarith)
    linarith
  have hsq : (↑(n + 1) : ℝ) ^ 2 = (↑n : ℝ) ^ 2 + 2 * ↑n + 1 := by push_cast; ring
  have hexp_factor : exp (-π * (↑(n + 1) : ℝ) ^ 2 * exp (4 * u)) ≤
      exp (-π * ↑n) * exp (-(π * exp (4 * u))) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    -- Need: -π(n+1)²e^{4u} ≤ -πn - πe^{4u}
    -- ⟺ π·n + π·e^{4u} ≤ π·(n+1)²·e^{4u}
    rw [hsq]
    have := mul_le_mul_of_nonneg_left hexp_ineq (le_of_lt pi_pos)
    linarith
  -- Step 3: Combine poly and exp bounds
  have h_poly_nn : 0 ≤ 2 * π ^ 2 * (↑(n + 1) : ℝ) ^ 4 * exp (9 * u) := by positivity
  calc (2 * π ^ 2 * (↑(n + 1) : ℝ) ^ 4 * exp (9 * u) -
        3 * π * (↑(n + 1) : ℝ) ^ 2 * exp (5 * u)) *
        exp (-π * (↑(n + 1) : ℝ) ^ 2 * exp (4 * u))
      ≤ 2 * π ^ 2 * (↑(n + 1) : ℝ) ^ 4 * exp (9 * u) *
        exp (-π * (↑(n + 1) : ℝ) ^ 2 * exp (4 * u)) :=
        mul_le_mul_of_nonneg_right hpoly_le (exp_pos _).le
    _ ≤ 2 * π ^ 2 * (↑(n + 1) : ℝ) ^ 4 * exp (9 * u) *
        (exp (-π * ↑n) * exp (-(π * exp (4 * u)))) :=
        mul_le_mul_of_nonneg_left hexp_factor h_poly_nn
    _ = 2 * π ^ 2 * (↑(n + 1) : ℝ) ^ 4 * exp (-π * ↑n) *
        (exp (9 * u) * exp (-(π * exp (4 * u)))) := by ring
    _ = 2 * π ^ 2 * (↑(n + 1) : ℝ) ^ 4 * exp (-π * ↑n) *
        exp (9 * u + -(π * exp (4 * u))) := by rw [← exp_add]
    _ = 2 * π ^ 2 * (↑(n + 1) : ℝ) ^ 4 * exp (-π * ↑n) *
        exp (9 * u - π * exp (4 * u)) := by ring_nf

/-- The series `∑ (n+1)⁴ · exp(-πn)` converges. -/
private theorem summable_carrier_bound_series :
    Summable (fun n : ℕ => (↑(n + 1) : ℝ) ^ 4 * exp (-π * ↑n)) := by
  -- (n+1)⁴exp(-πn) = exp(π) · (n+1)⁴exp(-π(n+1)) = exp(π) · f(n+1) where f(n)=n⁴exp(-πn)
  have hf := summable_pow_mul_exp_neg_nat_mul 4 pi_pos
  -- f ∘ succ is summable
  have hshift : Summable ((fun n : ℕ => (n : ℝ) ^ 4 * exp (-π * ↑n)) ∘ (· + 1)) :=
    hf.comp_injective (fun a b hab => by omega)
  -- Rewrite f(n+1) as (n+1)⁴exp(-π(n+1))
  have hshift' : Summable (fun n : ℕ => (↑(n + 1) : ℝ) ^ 4 * exp (-π * ↑(n + 1))) := by
    exact hshift
  -- exp(π) · f(n+1) is summable
  have hmul : Summable (fun n : ℕ => exp π * ((↑(n + 1) : ℝ) ^ 4 * exp (-π * ↑(n + 1)))) :=
    hshift'.mul_left _
  -- Our series equals exp(π) · f(n+1); convert
  convert hmul using 1
  ext n
  have : -π * (↑n : ℝ) = -π * ↑(n + 1) + π := by push_cast; ring
  rw [this, exp_add, mul_comm (exp π)]
  ring

/-- Gaussian upper bound for exp(9u − πe^{4u}). -/
private theorem exp_gaussian_bound (u : ℝ) :
    exp (9 * |u| - π * exp (4 * |u|)) ≤ exp (9 / 4 - u ^ 2) := by
  apply exp_le_exp.mpr
  -- Need: 9|u| − πe^{4|u|} ≤ 9/4 − u²
  have h_taylor : 8 * u ^ 2 ≤ exp (4 * |u|) := by
    have hab : (0 : ℝ) ≤ 4 * |u| := by positivity
    have h2 := @Real.pow_div_factorial_le_exp (4 * |u|) hab 2
    simp only [Nat.factorial] at h2
    have h_abs2 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    rw [h_abs2]; nlinarith
  have h_pi_exp : 8 * π * u ^ 2 ≤ π * exp (4 * |u|) := by
    nlinarith [pi_pos]
  have h_lin : 9 * |u| ≤ 9 * u ^ 2 + 9 / 4 := by
    nlinarith [sq_abs u, sq_nonneg (|u| - 1 / 2)]
  nlinarith [sq_nonneg u, show (10 : ℝ) < 8 * π from by nlinarith [pi_gt_three]]

/-- Each phi_term n is continuous as a function of u. -/
theorem phi_term_continuous (n : ℕ) : Continuous (phi_term n) := by
  unfold phi_term; fun_prop

/-- Uniform bound for phi_term on a bounded interval: for u ∈ [a, b],
    |phi_term (n+1) u| ≤ C(a,b) · (n+1)^4 · exp(-π·e^{4a}·(n+1)). -/
private theorem phi_term_uniform_bound_on_Icc (a b : ℝ) (_hab : a ≤ b) (n : ℕ)
    (u : ℝ) (hu : u ∈ Set.Icc a b) :
    ‖phi_term (n + 1) u‖ ≤
      (2 * π ^ 2 * exp (9 * b) + 3 * π * exp (5 * b)) *
        ((↑n + 1) ^ 4 * exp (-(π * exp (4 * a)) * (↑n + 1))) := by
  rw [Real.norm_eq_abs]
  unfold phi_term
  rw [abs_mul, abs_of_pos (exp_pos _)]
  set m := (↑(n + 1) : ℝ)
  set δ := exp (4 * a)
  set C := 2 * π ^ 2 * exp (9 * b) + 3 * π * exp (5 * b)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hm_ge : (1 : ℝ) ≤ m := by
    show (1 : ℝ) ≤ ↑(n + 1)
    exact Nat.one_le_cast.mpr (Nat.succ_le_succ (Nat.zero_le n))
  have hm2 : m ≤ m ^ 2 := by nlinarith
  -- Polynomial bound via triangle inequality
  have hpoly : |2 * π ^ 2 * m ^ 4 * exp (9 * u) -
      3 * π * m ^ 2 * exp (5 * u)| ≤ C * m ^ 4 := by
    have hA : 0 ≤ 2 * π ^ 2 * m ^ 4 * exp (9 * u) := by positivity
    have hB : 0 ≤ 3 * π * m ^ 2 * exp (5 * u) := by positivity
    have h9 : exp (9 * u) ≤ exp (9 * b) := exp_le_exp.mpr (by nlinarith [hu.2])
    have h5 : exp (5 * u) ≤ exp (5 * b) := exp_le_exp.mpr (by nlinarith [hu.2])
    -- |a - b| ≤ |a| + |b| = a + b (both nonneg)
    have htri : |2 * π ^ 2 * m ^ 4 * exp (9 * u) - 3 * π * m ^ 2 * exp (5 * u)| ≤
        2 * π ^ 2 * m ^ 4 * exp (9 * u) + 3 * π * m ^ 2 * exp (5 * u) := by
      rw [abs_le]; constructor <;> linarith
    -- Bound each: a ≤ 2π²exp(9b)m⁴, b ≤ 3πexp(5b)m⁴ (using m² ≤ m⁴)
    have ha_le : 2 * π ^ 2 * m ^ 4 * exp (9 * u) ≤ 2 * π ^ 2 * exp (9 * b) * m ^ 4 := by
      have h2π : (0 : ℝ) ≤ 2 * π ^ 2 := by positivity
      have hm4 : (0 : ℝ) ≤ m ^ 4 := by positivity
      calc 2 * π ^ 2 * m ^ 4 * exp (9 * u)
          = 2 * π ^ 2 * (m ^ 4 * exp (9 * u)) := by ring
        _ ≤ 2 * π ^ 2 * (m ^ 4 * exp (9 * b)) := by
            apply mul_le_mul_of_nonneg_left _ h2π
            exact mul_le_mul_of_nonneg_left h9 hm4
        _ = 2 * π ^ 2 * exp (9 * b) * m ^ 4 := by ring
    have hb_le : 3 * π * m ^ 2 * exp (5 * u) ≤ 3 * π * exp (5 * b) * m ^ 4 := by
      have h3π : (0 : ℝ) ≤ 3 * π := by positivity
      have hm24 : m ^ 2 ≤ m ^ 4 := by nlinarith
      calc 3 * π * m ^ 2 * exp (5 * u)
          = 3 * π * (m ^ 2 * exp (5 * u)) := by ring
        _ ≤ 3 * π * (m ^ 4 * exp (5 * b)) := by
            apply mul_le_mul_of_nonneg_left _ h3π
            exact mul_le_mul hm24 h5 (exp_pos _).le (by positivity)
        _ = 3 * π * exp (5 * b) * m ^ 4 := by ring
    calc |2 * π ^ 2 * m ^ 4 * exp (9 * u) - 3 * π * m ^ 2 * exp (5 * u)|
        ≤ 2 * π ^ 2 * m ^ 4 * exp (9 * u) + 3 * π * m ^ 2 * exp (5 * u) := htri
      _ ≤ 2 * π ^ 2 * exp (9 * b) * m ^ 4 + 3 * π * exp (5 * b) * m ^ 4 := by linarith
      _ = C * m ^ 4 := by
        show _ = (2 * π ^ 2 * exp (9 * b) + 3 * π * exp (5 * b)) * m ^ 4; ring
  -- Exponential bound: exp(-πm²δ') ≤ exp(-πδm) since m² ≥ m and δ' ≥ δ
  have hexp : exp (-π * m ^ 2 * exp (4 * u)) ≤ exp (-(π * δ) * m) := by
    apply exp_le_exp.mpr
    have h4 : δ ≤ exp (4 * u) := exp_le_exp.mpr (by nlinarith [hu.1])
    -- Need: -(π * δ) * m ≤ -π * m² * exp(4u)
    -- i.e., π * m² * exp(4u) ≤ π * δ * m  is FALSE. We need the reverse.
    -- Actually: -π * m² * exp(4u) ≤ -(π * δ) * m
    -- ↔ (π * δ) * m ≤ π * m² * exp(4u)
    -- ↔ δ * m ≤ m² * exp(4u) (divide by π > 0)
    -- Since m ≥ 1: m² ≥ m, and exp(4u) ≥ δ, so m² * exp(4u) ≥ m * δ
    have hme : m * δ ≤ m ^ 2 * exp (4 * u) := by
      calc m * δ ≤ m * exp (4 * u) := by nlinarith
        _ ≤ m ^ 2 * exp (4 * u) := by nlinarith [exp_pos (4 * u)]
    nlinarith [pi_pos]
  calc |2 * π ^ 2 * m ^ 4 * exp (9 * u) - 3 * π * m ^ 2 * exp (5 * u)| *
        exp (-π * m ^ 2 * exp (4 * u))
      ≤ C * m ^ 4 * exp (-(π * δ) * m) := by
        apply mul_le_mul hpoly hexp (exp_pos _).le; positivity
    _ = C * (m ^ 4 * exp (-(π * δ) * m)) := by ring
    _ = (2 * π ^ 2 * exp (9 * b) + 3 * π * exp (5 * b)) *
        ((↑n + 1) ^ 4 * exp (-(π * exp (4 * a)) * (↑n + 1))) := by
      show (2 * π ^ 2 * exp (9 * b) + 3 * π * exp (5 * b)) *
          ((↑(n + 1) : ℝ) ^ 4 * exp (-(π * exp (4 * a)) * (↑(n + 1) : ℝ))) = _
      push_cast; ring

set_option maxHeartbeats 400000 in
/-- The uniform bound series is summable for any coefficient C and rate r > 0. -/
private theorem phi_term_bound_summable_general (C : ℝ) {r : ℝ} (hr : 0 < r) :
    Summable (fun n : ℕ => C *
      ((↑n + 1) ^ 4 * exp (-r * (↑n + 1)))) := by
  apply Summable.mul_left
  have h0 := summable_pow_mul_exp_neg_nat_mul 4 hr
  have : (fun n : ℕ => (↑n + 1 : ℝ) ^ 4 * exp (-r * (↑n + 1))) =
      (fun n : ℕ => (n : ℝ) ^ 4 * exp (-r * ↑n)) ∘ (· + 1) := by
    ext n; simp [Function.comp]
  rw [this]
  exact h0.comp_injective (fun a b hab => by omega)

/-- The full carrier is continuous. -/
theorem phi_carrier_continuous : Continuous phi_carrier := by
  unfold phi_carrier
  apply Continuous.const_mul
  rw [continuous_iff_continuousAt]
  intro u₀
  -- Use continuousOn_tsum on Ioo (u₀ - 1) (u₀ + 1), then deduce ContinuousAt
  set a := u₀ - 1
  set b := u₀ + 1
  have hab : a ≤ b := by linarith
  have hu₀ : u₀ ∈ Set.Ioo a b := by constructor <;> linarith
  -- The uniform bound on [a, b]
  set w := fun n : ℕ => (2 * π ^ 2 * exp (9 * b) + 3 * π * exp (5 * b)) *
      ((↑n + 1) ^ 4 * exp (-(π * exp (4 * a)) * (↑n + 1)))
  have hw_sum : Summable w := phi_term_bound_summable_general _ (by positivity : 0 < π * exp (4 * a))
  have hcon : ContinuousOn (fun u => ∑' n, phi_term (n + 1) u) (Set.Icc a b) := by
    apply continuousOn_tsum
    · intro n; exact (phi_term_continuous (n + 1)).continuousOn
    · exact hw_sum
    · intro n u hu; exact phi_term_uniform_bound_on_Icc a b hab n u hu
  -- Icc a b is a neighborhood of u₀ since u₀ ∈ Ioo a b ⊆ Icc a b
  exact hcon.continuousAt (Icc_mem_nhds hu₀.1 hu₀.2)


set_option maxHeartbeats 1600000 in
/-- The full carrier Φ(|u|) is integrable on ℝ.

Proof strategy:
1. For u ≥ 0, each phi_term(n+1, u) ≤ 2π²(n+1)⁴exp(-πn) · exp(9u − πe^{4u})
2. Sum: phi_carrier(u) ≤ 8π² · S · exp(9u − πe^{4u}) where S = ∑(n+1)⁴exp(-πn)
3. Gaussian bound: exp(9|u| − πe^{4|u|}) ≤ exp(9/4 − u²)
4. Result: phi_carrier(|u|) ≤ K · exp(-u²) with K = 8π²·S·exp(9/4). -/
theorem phi_carrier_abs_integrable :
    Integrable (fun u : ℝ => phi_carrier |u|) := by
  -- Constants
  have hS_pos : 0 < ∑' (n : ℕ), (↑(n + 1) : ℝ) ^ 4 * exp (-π * ↑n) := by
    have h1 := summable_carrier_bound_series.le_tsum 0 (fun n _ => by positivity)
    have h2 : (0 : ℝ) < ↑(0 + 1 : ℕ) ^ 4 * exp (-π * ↑(0 : ℕ)) := by positivity
    exact lt_of_lt_of_le h2 h1
  set S := ∑' (n : ℕ), (↑(n + 1) : ℝ) ^ 4 * exp (-π * ↑n) with S_def
  set K := 8 * π ^ 2 * S * exp (9 / 4) with K_def
  have hK_pos : 0 < K := by positivity
  -- Gaussian dominator is integrable
  have hdom : Integrable (fun u : ℝ => K * exp (-(1 : ℝ) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq one_pos).const_mul K
  apply hdom.mono
  · exact (Continuous.comp phi_carrier_continuous continuous_abs).aestronglyMeasurable
  · refine ae_of_all _ fun u => ?_
    rw [Real.norm_of_nonneg (phi_carrier_nonneg |u| (abs_nonneg u)),
        Real.norm_of_nonneg (by positivity : 0 ≤ K * exp _)]
    unfold phi_carrier
    -- Key bound: each phi_term ≤ bound_n · g(u), sum bound_n = S, and g(u) ≤ Gaussian
    -- Use phi_term_upper_bound for the pointwise bound
    have hsumm := phi_term_summable |u|
    -- Step 1: tsum of phi_term ≤ tsum of upper bounds
    -- Each bound factors as c(n) * g(u) where c(n) = 2π²(n+1)⁴exp(-πn), g(u) = exp(9|u|-πe^{4|u|})
    -- So tsum of bounds = g(u) * 2π² * S
    have hg : exp (9 * |u| - π * exp (4 * |u|)) ≤ exp (9 / 4 - u ^ 2) :=
      exp_gaussian_bound u
    -- Direct bound without intermediate tsum
    suffices h : 4 * ∑' n, phi_term (n + 1) |u| ≤ K * exp (-(1 : ℝ) * u ^ 2) from h
    -- Bound each summand via phi_term_upper_bound
    have hle : ∀ n : ℕ, phi_term (n + 1) |u| ≤
        2 * π ^ 2 * (↑(n + 1) : ℝ) ^ 4 * exp (-π * ↑n) *
          exp (9 * |u| - π * exp (4 * |u|)) :=
      fun n => phi_term_upper_bound n |u| (abs_nonneg u)
    -- tsum bound
    have h_summ_bound : Summable (fun n : ℕ =>
        2 * π ^ 2 * (↑(n + 1) : ℝ) ^ 4 * exp (-π * ↑n) *
          exp (9 * |u| - π * exp (4 * |u|))) := by
      have := (summable_carrier_bound_series.mul_left (2 * π ^ 2)).mul_right
          (exp (9 * |u| - π * exp (4 * |u|)))
      refine this.congr fun n => ?_; ring
    -- Step 2: bound the tsum
    have htsum_le := hsumm.tsum_le_tsum hle h_summ_bound
    -- Step 3: factor constant out
    have hfactor_eq : ∀ n : ℕ, 2 * π ^ 2 * (↑(n + 1) : ℝ) ^ 4 * exp (-π * ↑n) *
        exp (9 * |u| - π * exp (4 * |u|)) =
        (2 * π ^ 2 * exp (9 * |u| - π * exp (4 * |u|))) *
          ((↑(n + 1) : ℝ) ^ 4 * exp (-π * ↑n)) := fun n => by ring
    have hfactor : ∑' (n : ℕ), (2 * π ^ 2 * (↑(n + 1) : ℝ) ^ 4 * exp (-π * ↑n) *
        exp (9 * |u| - π * exp (4 * |u|))) =
        2 * π ^ 2 * exp (9 * |u| - π * exp (4 * |u|)) * S := by
      simp_rw [hfactor_eq]; exact tsum_mul_left
    -- Step 4: chain the bounds
    have h94 : (9 : ℝ) / 4 - u ^ 2 = 9 / 4 + -(u ^ 2) := by ring
    calc 4 * ∑' n, phi_term (n + 1) |u|
        ≤ 4 * (2 * π ^ 2 * exp (9 * |u| - π * exp (4 * |u|)) * S) := by
          linarith [htsum_le, hfactor]
      _ = 8 * π ^ 2 * S * exp (9 * |u| - π * exp (4 * |u|)) := by ring
      _ ≤ 8 * π ^ 2 * S * exp (9 / 4 - u ^ 2) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = 8 * π ^ 2 * S * (exp (9 / 4) * exp (-(u ^ 2))) := by
          rw [h94, exp_add]
        _ = K * exp (-(1 : ℝ) * u ^ 2) := by rw [K_def]; ring_nf

end SymSeq
