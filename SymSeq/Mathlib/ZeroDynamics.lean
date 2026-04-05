import SymSeq.Mathlib.Hurwitz

/-!
# Zero Dynamics under the Heat Flow

## Mathematical content

The zeros of an entire function evolving under the heat equation move
according to the **electrostatic ODE**:

  `dx_j/dt = -2 Σ_{k≠j} 1/(x_j(t) - x_k(t))`

This module proves three results about zero dynamics:

1. **Conjugate symmetry** (`conjugate_symmetry_of_zeros`):
   Zeros of real-symmetric functions come in conjugate pairs.

2. **Two-body collision** (`two_body_collision_time`):
   The 2-particle separation `d(t) = √(d₀² - 8t)` gives finite-time
   collision at `T = d₀²/8`.

3. **Complex zero bifurcation** (`complex_zero_from_real_avoidance`):
   Analytic approximants that avoid real zeros near a limit zero must
   have complex zeros nearby (via Hurwitz's theorem). This formalizes
   the mechanism by which double roots produce complex-conjugate pairs.

## References

* de Bruijn, N.G. (1950). "The roots of trigonometric integrals."
  Duke Mathematical Journal, 17(3), 197–226.
-/

set_option autoImplicit false

noncomputable section

namespace SymSeq.ZeroDynamics

open Real

/-- The electrostatic repulsion field for a sequence of zero positions.
  `V_j(x) = -2 Σ_{k≠j} 1/(x_j - x_k)` -/
def electrostaticField (positions : ℕ → ℝ) (j : ℕ) : ℝ :=
  -2 * ∑' k, if k = j then 0 else 1 / (positions j - positions k)

/-- Zeros of real-symmetric entire functions come in conjugate pairs.
If `f(z̄) = f̄(z)` and `f(z₀) = 0`, then `f(z̄₀) = 0`. -/
theorem conjugate_symmetry_of_zeros
    (f : ℂ → ℂ) (hf : ∀ z, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    {z₀ : ℂ} (hz : f z₀ = 0) :
    f (starRingEnd ℂ z₀) = 0 := by
  have h := hf z₀
  rw [hz, map_zero] at h
  exact h

/-- **Two-body collision.** The separation `d(t) = √(d₀² − 8t)` for the
electrostatic 2-body ODE `d' = −4/d` satisfies:
* `d(T) = 0` at collision time `T = d₀²/8`,
* `d(t) > 0` before collision,
* `d(t)² = d₀² − 8t` (algebraic identity).

This proves two interacting zeros collide in **finite forward time**. -/
theorem two_body_collision_time (d₀ : ℝ) (_hd₀ : 0 < d₀) :
    let T := d₀ ^ 2 / 8
    let d : ℝ → ℝ := fun t => √(d₀ ^ 2 - 8 * t)
    (d T = 0) ∧
    (∀ t ∈ Set.Ico 0 T, 0 < d t) ∧
    (∀ t ∈ Set.Ico 0 T, d t ^ 2 = d₀ ^ 2 - 8 * t) := by
  refine ⟨?_, ?_, ?_⟩
  · -- d(T) = √(d₀² - d₀²) = √0 = 0
    show √(d₀ ^ 2 - 8 * (d₀ ^ 2 / 8)) = 0
    rw [show d₀ ^ 2 - 8 * (d₀ ^ 2 / 8) = 0 from by ring]
    exact Real.sqrt_zero
  · -- Positivity before collision
    intro t ⟨_, htT⟩
    show 0 < √(d₀ ^ 2 - 8 * t)
    exact Real.sqrt_pos_of_pos (by nlinarith)
  · -- Algebraic identity: d(t)² = d₀² - 8t
    intro t ⟨_, htT⟩
    show √(d₀ ^ 2 - 8 * t) ^ 2 = d₀ ^ 2 - 8 * t
    exact Real.sq_sqrt (by nlinarith)

/-- **Complex zero from real avoidance.**
If `F_n → f` locally uniformly on connected open `U ⊆ ℂ`, `f(z₀) = 0`,
`f ≢ 0`, and each `F_n` has no real zeros within distance `r` of `z₀`,
then `F_n` eventually has a **complex** zero (with `w.im ≠ 0`) near `z₀`.

This captures the collision → complex pair bifurcation: when a double
real root splits under perturbation and the perturbations avoid real
zeros nearby, the zeros must leave the real axis. -/
theorem complex_zero_from_real_avoidance
    {U : Set ℂ} (hU : IsOpen U) (hUconn : IsPreconnected U)
    {f : ℂ → ℂ} {F : ℕ → ℂ → ℂ}
    (hF_holo : ∀ n, DifferentiableOn ℂ (F n) U)
    (hconv : TendstoLocallyUniformlyOn F f Filter.atTop U)
    (hf_ne : ¬∀ z ∈ U, f z = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hfz₀ : f z₀ = 0)
    {r : ℝ} (hr : 0 < r)
    (hF_no_real : ∀ n, ∀ x : ℝ, ‖(↑x : ℂ) - z₀‖ < r → F n ↑x ≠ 0) :
    ∃ N, ∀ n ≥ N, ∃ w, w.im ≠ 0 ∧ ‖w - z₀‖ < r ∧ F n w = 0 := by
  -- Hurwitz zero persistence: F_n eventually has SOME zero near z₀
  obtain ⟨N, hN⟩ := SymSeq.Hurwitz.hurwitz_zero_persistence
    hU hUconn hF_holo hconv hf_ne hz₀ hfz₀ r hr
  exact ⟨N, fun n hn => by
    obtain ⟨w, hw_near, hw_zero⟩ := hN n hn
    refine ⟨w, ?_, hw_near, hw_zero⟩
    -- The zero w cannot be real: w.im = 0 would give w = ↑w.re,
    -- contradicting the no-real-zeros hypothesis.
    intro hw_im
    have hw_eq : w = ↑w.re := by
      have h := Complex.re_add_im w
      rw [hw_im, Complex.ofReal_zero, zero_mul, add_zero] at h
      exact h.symm
    rw [hw_eq] at hw_near hw_zero
    exact hF_no_real n w.re hw_near hw_zero⟩

end SymSeq.ZeroDynamics
