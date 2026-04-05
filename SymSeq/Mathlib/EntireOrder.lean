import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Order of Growth of an Entire Function

We define the order of growth ρ(f) and exponential type σ(f) of an
entire function, and prove basic properties.

**Proof status:** This file is now sorry-free. Definitions and the basic order
results used in the project are implemented without local placeholders.
-/

set_option autoImplicit false

noncomputable section

namespace SymSeq.EntireOrder

open Complex Real Finset
open scoped BigOperators

/-- The **order of growth** of an entire function `f`:
  `ρ(f) = inf {ρ ≥ 0 | ∃ C A > 0, ∀ z, ‖f z‖ ≤ C * exp(A * ‖z‖^ρ)}`.
  Returns `⊤` if no finite ρ works. -/
def entireOrder (f : ℂ → ℂ) : ENNReal :=
  sInf { r : ENNReal | ∃ (ρ : ℝ), 0 ≤ ρ ∧ ENNReal.ofReal ρ = r ∧
    ∃ C > 0, ∃ A > 0, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖ ^ ρ) }

/-- The **exponential type** of an entire function of order 1:
  `σ(f) = inf {σ ≥ 0 | ∃ C > 0, ∀ z, ‖f z‖ ≤ C * exp(σ * ‖z‖)}`. -/
def exponentialType (f : ℂ → ℂ) : ENNReal :=
  sInf { σ : ENNReal | ∃ (s : ℝ), 0 ≤ s ∧ ENNReal.ofReal s = σ ∧
    ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (s * ‖z‖) }

private lemma pow_le_factorial_mul_exp_rpow {ρ : ℝ} (hρ : 0 < ρ)
    (r : ℝ) (hr : 0 ≤ r) (i : ℕ) :
    r ^ i ≤ ↑(⌈(i : ℝ) / ρ⌉₊).factorial * Real.exp (r ^ ρ) := by
  set m := ⌈(i : ℝ) / ρ⌉₊
  by_cases h1 : r ≤ 1
  · -- r ≤ 1: r^i ≤ 1 ≤ m! * exp(r^ρ)
    calc r ^ i ≤ 1 := pow_le_one₀ hr h1
      _ ≤ 1 * 1 := (mul_one 1).symm.le
      _ ≤ ↑m.factorial * Real.exp (r ^ ρ) := by
          apply mul_le_mul
          · exact Nat.one_le_cast.mpr (Nat.factorial_pos m)
          · exact one_le_exp (rpow_nonneg hr ρ)
          · linarith
          · exact Nat.cast_nonneg _
  · -- r > 1: r^i = r^(i:ℝ) ≤ r^(ρ*m) = (r^ρ)^m ≤ m! * exp(r^ρ)
    push_neg at h1
    have hr1 : 1 ≤ r := h1.le
    have him : (i : ℝ) ≤ ρ * ↑m := by
      rw [mul_comm]
      exact (div_le_iff₀ hρ).mp (Nat.le_ceil _)
    calc r ^ i = r ^ (i : ℝ) := (rpow_natCast r i).symm
      _ ≤ r ^ (ρ * ↑m) := rpow_le_rpow_of_exponent_le hr1 him
      _ = (r ^ ρ) ^ (m : ℝ) := rpow_mul hr ρ ↑m
      _ = (r ^ ρ) ^ m := rpow_natCast _ m
      _ ≤ ↑m.factorial * Real.exp (r ^ ρ) := by
          have h := pow_div_factorial_le_exp (r ^ ρ) (rpow_nonneg hr ρ) m
          rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at h
          linarith

/-- A polynomial has order 0. -/
theorem entireOrder_polynomial (p : Polynomial ℂ) :
    entireOrder (fun z => p.eval z) = 0 := by
  simp only [entireOrder]
  refine le_antisymm ?_ (zero_le _)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  apply csInf_le'
  set ρ := (ε : ℝ) with hρ_def
  have hρ : 0 < ρ := NNReal.coe_pos.mpr hε
  refine ⟨ρ, hρ.le, ENNReal.ofReal_coe_nnreal, ?_⟩
  set n := p.natDegree
  set M := ⌈(n : ℝ) / ρ⌉₊
  set S := (range (n + 1)).sum (fun i => ‖p.coeff i‖) with hS_def
  refine ⟨S * ↑M.factorial + 1, by positivity, 1, one_pos, fun z => ?_⟩
  rw [one_mul]
  have key : ∀ i ∈ range (n + 1), ‖p.coeff i‖ * ‖z‖ ^ i ≤
      ‖p.coeff i‖ * (↑M.factorial * Real.exp (‖z‖ ^ ρ)) := by
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have him : i ≤ n := Nat.lt_add_one_iff.mp (mem_range.mp hi)
    have hM : ⌈(i : ℝ) / ρ⌉₊ ≤ M := by
      apply Nat.ceil_le_ceil
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr him) hρ.le
    calc ‖z‖ ^ i ≤ ↑(⌈(i : ℝ) / ρ⌉₊).factorial * Real.exp (‖z‖ ^ ρ) :=
            pow_le_factorial_mul_exp_rpow hρ ‖z‖ (norm_nonneg z) i
      _ ≤ ↑M.factorial * Real.exp (‖z‖ ^ ρ) := by
            apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
            exact Nat.cast_le.mpr (Nat.factorial_le hM)
  calc ‖p.eval z‖
      = ‖(range (n + 1)).sum (fun i => p.coeff i * z ^ i)‖ := by
          rw [Polynomial.eval_eq_sum_range]
    _ ≤ (range (n + 1)).sum (fun i => ‖p.coeff i * z ^ i‖) := norm_sum_le _ _
    _ ≤ (range (n + 1)).sum (fun i => ‖p.coeff i‖ * ‖z‖ ^ i) := by
          apply sum_le_sum; intro i _
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_pow_le z i) (norm_nonneg _)
    _ ≤ (range (n + 1)).sum (fun i => ‖p.coeff i‖ * (↑M.factorial * Real.exp (‖z‖ ^ ρ))) :=
          sum_le_sum key
    _ = S * (↑M.factorial * Real.exp (‖z‖ ^ ρ)) := (sum_mul _ _ _).symm
    _ = S * ↑M.factorial * Real.exp (‖z‖ ^ ρ) := (mul_assoc _ _ _).symm
    _ ≤ (S * ↑M.factorial + 1) * Real.exp (‖z‖ ^ ρ) := by
          nlinarith [exp_pos (‖z‖ ^ ρ)]

/-- `exp` has order 1. -/
theorem entireOrder_exp : entireOrder Complex.exp = 1 := by
  simp only [entireOrder]
  refine le_antisymm ?upper ?lower
  case upper =>
    apply csInf_le'
    exact ⟨1, zero_le_one, ENNReal.ofReal_one, 1, one_pos, 1, one_pos, fun z => by
      simp only [one_mul, rpow_one]; exact Complex.norm_exp_le_exp_norm z⟩
  case lower =>
    rw [show (1 : ENNReal) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm]
    refine le_csInf ⟨_, 1, zero_le_one, ENNReal.ofReal_one, 1, one_pos, 1, one_pos, fun z => by
      simp only [one_mul, rpow_one]; exact Complex.norm_exp_le_exp_norm z⟩ ?_
    intro r ⟨ρ, hρ_nn, hρ_eq, C, hC, A, hA, bound⟩
    rw [← hρ_eq]
    rw [ENNReal.ofReal_le_ofReal_iff hρ_nn]
    -- Need: 1 ≤ ρ. By contradiction, assume ρ < 1.
    by_contra h_lt; push_neg at h_lt
    -- Specialize bound to z = (↑t : ℂ) for t : ℝ, t ≥ 0
    have bound_real : ∀ t : ℝ, 0 ≤ t → Real.exp t ≤ C * Real.exp (A * t ^ ρ) := by
      intro t ht
      have h := bound (↑t : ℂ)
      rw [Complex.norm_exp, Complex.ofReal_re,
          show (‖(↑t : ℂ)‖ : ℝ) = t from by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]] at h
      exact h
    -- t - A * t^ρ → ∞, but is bounded above by log C. Contradiction.
    have h_sub_pos : 0 < 1 - ρ := by linarith
    -- A * t^(ρ-1) → 0 as t → ∞. Eventually < 1/2.
    have h_ev : ∀ᶠ t in Filter.atTop, A * t ^ (ρ - 1) < 1 / 2 := by
      have h1 := tendsto_rpow_neg_atTop h_sub_pos
      rw [show -(1 - ρ) = ρ - 1 from by ring] at h1
      have h2 := h1.eventually (Iio_mem_nhds (show (0:ℝ) < 1/(2*A) from by positivity))
      exact h2.mono fun t ht => by
        have : t ^ (ρ - 1) < 1 / (2 * A) := ht
        calc A * t ^ (ρ - 1) < A * (1 / (2 * A)) := mul_lt_mul_of_pos_left this hA
          _ = 1 / 2 := by field_simp
    -- There exists N such that for all t ≥ N, A * t^ρ ≤ t/2 and t ≥ 0
    obtain ⟨N, hN⟩ := (h_ev.and (Filter.eventually_ge_atTop (max 1 (2 * (Real.log C + 1))))).exists
    have hN1 : 1 ≤ N := le_of_max_le_left hN.2
    have hN_bound : A * N ^ (ρ - 1) < 1 / 2 := hN.1
    -- A * N^ρ < N/2
    have hN_rpow : A * N ^ ρ < N / 2 := by
      have hN_pos : (0 : ℝ) < N := by linarith
      have key : N ^ ρ = N ^ (ρ - 1) * N := by
        have h1 := rpow_add hN_pos (ρ - 1) 1
        rw [rpow_one, sub_add_cancel] at h1; exact h1
      rw [key, ← mul_assoc]
      calc A * N ^ (ρ - 1) * N < 1 / 2 * N := by
              exact mul_lt_mul_of_pos_right hN_bound hN_pos
        _ = N / 2 := by ring
    -- N - A * N^ρ > N/2 ≥ log C + 1
    have hN_big : Real.log C + 1 < N - A * N ^ ρ := by
      have := le_of_max_le_right hN.2
      linarith
    -- exp(N) > C * exp(A * N^ρ)
    have h_contra : C * Real.exp (A * N ^ ρ) < Real.exp N := by
      calc C * Real.exp (A * N ^ ρ)
          = Real.exp (Real.log C + A * N ^ ρ) := by
            rw [Real.exp_add, Real.exp_log hC]
        _ < Real.exp N := Real.exp_strictMono (by linarith)
    linarith [bound_real N (by linarith : (0 : ℝ) ≤ N)]

/-- Helper: if `f` has a growth bound at exponent `ρ`, then `entireOrder f ≤ ofReal ρ`. -/
private lemma entireOrder_le_of_bound (f : ℂ → ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {C : ℝ} (hC : 0 < C) {A : ℝ} (hA : 0 < A)
    (h : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖ ^ ρ)) :
    entireOrder f ≤ ENNReal.ofReal ρ :=
  csInf_le ⟨0, fun _ _ => zero_le _⟩ ⟨ρ, hρ, rfl, C, hC, A, hA, h⟩

/-- The order of a product is at most the max of orders. -/
theorem entireOrder_mul (f g : ℂ → ℂ)
  (_hf : Differentiable ℂ f) (_hg : Differentiable ℂ g) :
    entireOrder (f * g) ≤ max (entireOrder f) (entireOrder g) := by
  -- Use: a ≤ b when ∀ ε > 0, b < ⊤ → a ≤ b + ε
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε h_top
  -- max < ⊤ means both are < ⊤, so both growth sets are nonempty
  have hf_top : entireOrder f ≠ ⊤ :=
    ne_top_of_le_ne_top (ne_of_lt h_top) (le_max_left _ _)
  have hg_top : entireOrder g ≠ ⊤ :=
    ne_top_of_le_ne_top (ne_of_lt h_top) (le_max_right _ _)
  -- entireOrder f < entireOrder f + ε, extract a witness from the growth set
  have hf_lt : entireOrder f < entireOrder f + ↑ε :=
    ENNReal.lt_add_right hf_top (ENNReal.coe_pos.mpr hε).ne'
  have hg_lt : entireOrder g < entireOrder g + ↑ε :=
    ENNReal.lt_add_right hg_top (ENNReal.coe_pos.mpr hε).ne'
  -- Since sInf < b with nonempty set, ∃ member < b
  have hSf_ne : { r : ENNReal | ∃ ρ : ℝ, 0 ≤ ρ ∧ ENNReal.ofReal ρ = r ∧
      ∃ C > 0, ∃ A > 0, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖ ^ ρ) }.Nonempty := by
    by_contra he; simp [Set.not_nonempty_iff_eq_empty] at he
    simp [entireOrder, he] at hf_top
  have hSg_ne : { r : ENNReal | ∃ ρ : ℝ, 0 ≤ ρ ∧ ENNReal.ofReal ρ = r ∧
      ∃ C > 0, ∃ A > 0, ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp (A * ‖z‖ ^ ρ) }.Nonempty := by
    by_contra he; simp [Set.not_nonempty_iff_eq_empty] at he
    simp [entireOrder, he] at hg_top
  rw [entireOrder] at hf_lt
  obtain ⟨_, ⟨ρf, hρf, rfl, Cf, hCf, Af, hAf, bf⟩, hrf⟩ :=
    (csInf_lt_iff ⟨0, fun _ _ => zero_le _⟩ hSf_ne).mp hf_lt
  rw [entireOrder] at hg_lt
  obtain ⟨_, ⟨ρg, hρg, rfl, Cg, hCg, Ag, hAg, bg⟩, hrg⟩ :=
    (csInf_lt_iff ⟨0, fun _ _ => zero_le _⟩ hSg_ne).mp hg_lt
  -- Build the product bound at ρ = max(ρf, ρg)
  set ρ := max ρf ρg with hρ_def
  have hρ_nn : 0 ≤ ρ := le_max_of_le_left hρf
  -- Key: ‖z‖^ρf ≤ 1 + ‖z‖^ρ and ‖z‖^ρg ≤ 1 + ‖z‖^ρ
  have rpow_le : ∀ z : ℂ, ‖z‖ ^ ρf ≤ 1 + ‖z‖ ^ ρ ∧ ‖z‖ ^ ρg ≤ 1 + ‖z‖ ^ ρ := by
    intro z
    refine ⟨?_, ?_⟩ <;> {
      by_cases hz : ‖z‖ ≤ 1
      · calc ‖z‖ ^ _ ≤ 1 := rpow_le_one (norm_nonneg z) hz (by positivity)
          _ ≤ 1 + ‖z‖ ^ ρ := le_add_of_nonneg_right (rpow_nonneg (norm_nonneg z) _)
      · push_neg at hz
        calc ‖z‖ ^ _ ≤ ‖z‖ ^ ρ :=
              rpow_le_rpow_of_exponent_le hz.le (by simp [ρ])
          _ ≤ 1 + ‖z‖ ^ ρ := le_add_of_nonneg_left zero_le_one }
  -- Product bound: ‖(f*g) z‖ ≤ (Cf*Cg*exp(Af+Ag)) * exp((Af+Ag) * ‖z‖^ρ)
  have bound_fg : ∀ z : ℂ, ‖(f * g) z‖ ≤
      (Cf * Cg * Real.exp (Af + Ag)) * Real.exp ((Af + Ag) * ‖z‖ ^ ρ) := by
    intro z
    rw [Pi.mul_apply, norm_mul]
    have hf_z := bf z
    have hg_z := bg z
    calc ‖f z‖ * ‖g z‖
        ≤ (Cf * Real.exp (Af * ‖z‖ ^ ρf)) * (Cg * Real.exp (Ag * ‖z‖ ^ ρg)) :=
          mul_le_mul hf_z hg_z (norm_nonneg _) (by positivity)
      _ = Cf * Cg * (Real.exp (Af * ‖z‖ ^ ρf) * Real.exp (Ag * ‖z‖ ^ ρg)) := by ring
      _ = Cf * Cg * Real.exp (Af * ‖z‖ ^ ρf + Ag * ‖z‖ ^ ρg) := by
          rw [← Real.exp_add]
      _ ≤ Cf * Cg * Real.exp ((Af + Ag) + (Af + Ag) * ‖z‖ ^ ρ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          have ⟨h1, h2⟩ := rpow_le z
          nlinarith
      _ = (Cf * Cg * Real.exp (Af + Ag)) * Real.exp ((Af + Ag) * ‖z‖ ^ ρ) := by
          rw [Real.exp_add]; ring
  -- Apply entireOrder_le_of_bound
  have h_le : entireOrder (f * g) ≤ ENNReal.ofReal ρ :=
    entireOrder_le_of_bound (f * g) hρ_nn (by positivity) (by positivity) bound_fg
  -- max(ofReal ρf, ofReal ρg) ≤ max(entireOrder f, entireOrder g) + ε
  calc entireOrder (f * g) ≤ ENNReal.ofReal ρ := h_le
    _ = max (ENNReal.ofReal ρf) (ENNReal.ofReal ρg) := by
        simp only [ρ]
        by_cases h : ρf ≤ ρg
        · rw [max_eq_right h, max_eq_right (ENNReal.ofReal_le_ofReal h)]
        · push_neg at h
          rw [max_eq_left h.le, max_eq_left (ENNReal.ofReal_le_ofReal h.le)]
    _ ≤ max (entireOrder f + ↑ε) (entireOrder g + ↑ε) :=
        max_le_max hrf.le hrg.le
    _ ≤ max (entireOrder f) (entireOrder g) + ↑ε := by
        simp [max_add_add_right]

end SymSeq.EntireOrder
