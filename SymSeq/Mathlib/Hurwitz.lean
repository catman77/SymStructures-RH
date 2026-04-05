import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Hurwitz's Theorem

If a sequence of analytic functions `f_n → f` locally uniformly on a **connected**
open set, each `f_n` has no zeros in the region, and `f ≢ 0`, then `f` has no zeros.

**Proof:** Uses the maximum modulus principle (minimum modulus for 1/F_n).
At any hypothetical zero z₀ of f:
1. Isolated zeros → f ≠ 0 on a punctured ball around z₀
2. |f| ≥ m > 0 on a small sphere
3. F_n → f uniformly on the closedBall → |F_n(z₀)| < m/2 but min|F_n| ≥ m/2 on sphere
4. Maximum modulus applied to 1/F_n: |F_n(z₀)| ≥ min|F_n| on sphere ≥ m/2
5. Contradiction: m/2 ≤ |F_n(z₀)| < m/2
-/

set_option autoImplicit false

namespace SymSeq.Hurwitz

open Complex Metric Filter Topology Function Set

/-- **Hurwitz's theorem (zero-free version).**
If `f_n` converges to `f` locally uniformly on a connected open set `U`,
each `f_n` is analytic and zero-free on `U`, and `f` is not identically
zero on `U`, then `f` is also zero-free on `U`. -/
theorem hurwitz_zero_free
    {U : Set ℂ} (hU : IsOpen U) (hUconn : IsPreconnected U)
    {f : ℂ → ℂ} {F : ℕ → ℂ → ℂ}
    (hF_holo : ∀ n, DifferentiableOn ℂ (F n) U)
    (hF_no_zeros : ∀ n, ∀ z ∈ U, F n z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F f atTop U)
    (hf_ne_zero : ∃ z ∈ U, f z ≠ 0) :
    ∀ z ∈ U, f z ≠ 0 := by
  -- Step 1: f is holomorphic on U (locally uniform limit of holomorphic functions)
  have hf_holo : DifferentiableOn ℂ f U :=
    hconv.differentiableOn (Eventually.of_forall hF_holo) hU
  -- Step 2: f is analytic on U
  have hf_analytic : AnalyticOnNhd ℂ f U := hf_holo.analyticOnNhd hU
  -- Step 3: By identity principle, either f = 0 on U or zeros are codiscrete
  rcases hf_analytic.eqOn_zero_or_eventually_ne_zero_of_preconnected hUconn with h_eq | _h_ne
  · -- Case: f = 0 on U → contradicts hf_ne_zero
    obtain ⟨w, hw, hfw⟩ := hf_ne_zero
    exact absurd (h_eq hw) hfw
  · -- Case: zeros are codiscrete → f ≠ 0 except on discrete set
    -- For any z₀ ∈ U: apply the local isolated zeros principle
    intro z₀ hz₀ hfz₀
    -- f(z₀) = 0 but f ≢ 0, so z₀ is an isolated zero
    have hf_ana_z₀ : AnalyticAt ℂ f z₀ := hf_analytic z₀ hz₀
    rcases hf_ana_z₀.eventually_eq_zero_or_eventually_ne_zero with h_loc_zero | h_punc_ne
    · -- f = 0 in a neighborhood → contradicts f ≢ 0 on connected U
      have : EqOn f 0 U :=
        hf_analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUconn hz₀ h_loc_zero
      obtain ⟨w, hw, hfw⟩ := hf_ne_zero
      exact hfw (this hw)
    · -- f ≠ 0 in punctured neighborhood of z₀
      rw [eventually_nhdsWithin_iff] at h_punc_ne
      rw [Metric.eventually_nhds_iff] at h_punc_ne
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := h_punc_ne
      have hU_nhds := hU.mem_nhds hz₀
      rw [Metric.mem_nhds_iff] at hU_nhds
      obtain ⟨r₂, hr₂_pos, hr₂⟩ := hU_nhds
      set r := min r₁ r₂ / 2 with hr_def
      have hr_pos : 0 < r := by positivity
      have hr_lt_r₁ : r < r₁ := by simp only [hr_def]; linarith [min_le_left r₁ r₂]
      have hr_lt_r₂ : r < r₂ := by simp only [hr_def]; linarith [min_le_right r₁ r₂]
      have hball_sub : closedBall z₀ r ⊆ U :=
        (closedBall_subset_ball hr_lt_r₂).trans hr₂
      have hf_sphere_ne : ∀ z ∈ Metric.sphere z₀ r, f z ≠ 0 := by
        intro z hz
        have hzr : dist z z₀ = r := Metric.mem_sphere.mp hz
        have hzne : z ≠ z₀ := by intro heq; rw [heq, dist_self] at hzr; linarith
        exact hr₁ (show dist z z₀ < r₁ by linarith) hzne
      -- Minimum of ‖f‖ on sphere > 0
      have h_sphere_compact : IsCompact (Metric.sphere z₀ r) := isCompact_sphere z₀ r
      have h_sphere_ne : (Metric.sphere z₀ r).Nonempty :=
        NormedSpace.sphere_nonempty.mpr (le_of_lt hr_pos)
      have h_norm_cont : ContinuousOn (fun z => ‖f z‖) (Metric.sphere z₀ r) :=
        (hf_holo.continuousOn.mono (Metric.sphere_subset_closedBall.trans hball_sub)).norm
      obtain ⟨z_min, hz_min_mem, hz_min_le⟩ :=
        h_sphere_compact.exists_isMinOn h_sphere_ne h_norm_cont
      set m := ‖f z_min‖ with hm_def
      have hm_pos : 0 < m := norm_pos_iff.mpr (hf_sphere_ne z_min hz_min_mem)
      -- Uniform convergence on closedBall → ‖F_N - f‖ < m/3
      have h_unif : TendstoUniformlyOn F f atTop (closedBall z₀ r) :=
        (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv
          (closedBall z₀ r) hball_sub (isCompact_closedBall z₀ r)
      rw [Metric.tendstoUniformlyOn_iff] at h_unif
      obtain ⟨N, hN⟩ := (h_unif (m / 3) (by linarith)).exists
      -- ‖F N z₀‖ < m/3
      have hFNz₀ : ‖F N z₀‖ < m / 3 := by
        have h := hN z₀ (Metric.mem_closedBall_self (le_of_lt hr_pos))
        rwa [dist_eq_norm, hfz₀, zero_sub, norm_neg] at h
      -- ‖F N z‖ ≥ 2m/3 on sphere (reverse triangle inequality)
      have hFN_sphere : ∀ z ∈ Metric.sphere z₀ r, 2 * m / 3 ≤ ‖F N z‖ := by
        intro z hz
        have h1 := hN z (Metric.sphere_subset_closedBall hz)
        rw [dist_eq_norm] at h1
        have h2 : m ≤ ‖f z‖ := hz_min_le hz
        have h3 := norm_sub_norm_le (f z) (F N z)
        linarith
      -- Maximum modulus for 1/(F N) → contradiction
      have h_inv_dcl : DiffContOnCl ℂ (fun z => (F N z)⁻¹) (Metric.ball z₀ r) :=
        ((hF_holo N).inv (hF_no_zeros N)).diffContOnCl_ball hball_sub
      have h_bdd_inv : ∀ z ∈ frontier (Metric.ball z₀ r),
          ‖(F N z)⁻¹‖ ≤ (2 * m / 3)⁻¹ := by
        intro z hz
        rw [norm_inv]
        exact inv_anti₀ (by linarith) (hFN_sphere z (frontier_ball_subset_sphere hz))
      have h_max := Complex.norm_le_of_forall_mem_frontier_norm_le
        Metric.isBounded_ball h_inv_dcl h_bdd_inv
        (subset_closure (Metric.mem_ball_self hr_pos))
      rw [norm_inv] at h_max
      have hFNz₀_pos : 0 < ‖F N z₀‖ :=
        norm_pos_iff.mpr (hF_no_zeros N z₀ hz₀)
      have h_ge : 2 * m / 3 ≤ ‖F N z₀‖ :=
        (inv_le_inv₀ hFNz₀_pos (by linarith)).mp h_max
      linarith

/-- **Hurwitz's theorem (zero-counting version).**
If `f_n → f` locally uniformly on a connected open set and `f(z₀) = 0`
with `f ≢ 0`, then for large `n`, `f_n` has a zero near `z₀`. -/
theorem hurwitz_zero_persistence
    {U : Set ℂ} (hU : IsOpen U) (hUconn : IsPreconnected U)
    {f : ℂ → ℂ} {F : ℕ → ℂ → ℂ}
    (hF_holo : ∀ n, DifferentiableOn ℂ (F n) U)
    (hconv : TendstoLocallyUniformlyOn F f atTop U)
    (hf_ne_const_zero : ¬∀ z ∈ U, f z = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hfz₀ : f z₀ = 0) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∃ w, ‖w - z₀‖ < ε ∧ F n w = 0 := by
  intro ε hε
  have hf_holo : DifferentiableOn ℂ f U :=
    hconv.differentiableOn (Eventually.of_forall hF_holo) hU
  have hf_analytic : AnalyticOnNhd ℂ f U := hf_holo.analyticOnNhd hU
  -- z₀ is an isolated zero since f ≢ 0
  have hf_ana_z₀ : AnalyticAt ℂ f z₀ := hf_analytic z₀ hz₀
  have h_punc : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 := by
    rcases hf_ana_z₀.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      exact hf_ne_const_zero fun z hz =>
        (hf_analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUconn hz₀ h) hz
    · exact h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_punc
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := h_punc
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz₀)
  set r := min (min r₁ r₂) ε / 2 with hr_def
  have hr_pos : 0 < r := by positivity
  have hr_lt_ε : r < ε := by
    simp only [hr_def]; linarith [min_le_right (min r₁ r₂) ε]
  have hr_lt_r₁ : r < r₁ := by
    simp only [hr_def]; linarith [min_le_left r₁ r₂, min_le_left (min r₁ r₂) ε]
  have hr_lt_r₂ : r < r₂ := by
    simp only [hr_def]; linarith [min_le_right r₁ r₂, min_le_left (min r₁ r₂) ε]
  have hball_sub : closedBall z₀ r ⊆ U := (closedBall_subset_ball hr_lt_r₂).trans hr₂
  have hf_sphere : ∀ z ∈ Metric.sphere z₀ r, f z ≠ 0 := by
    intro z hz
    have hzr := Metric.mem_sphere.mp hz
    have hzne : z ≠ z₀ := by intro h; rw [h, dist_self] at hzr; linarith
    exact hr₁ (show dist z z₀ < r₁ by linarith) hzne
  obtain ⟨z_min, hz_min_mem, hz_min_le⟩ :=
    (isCompact_sphere z₀ r).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr (le_of_lt hr_pos))
      ((hf_holo.continuousOn.mono (Metric.sphere_subset_closedBall.trans hball_sub)).norm)
  set m := ‖f z_min‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hf_sphere z_min hz_min_mem)
  -- Uniform convergence on closedBall
  have h_unif : TendstoUniformlyOn F f atTop (closedBall z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv
      _ hball_sub (isCompact_closedBall z₀ r)
  rw [Metric.tendstoUniformlyOn_iff] at h_unif
  have h_ev := h_unif (m / 3) (by linarith)
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨N, hN⟩ := h_ev
  refine ⟨N, fun n hn => ?_⟩
  have hNn := hN n hn
  by_contra h_no_zero
  push_neg at h_no_zero
  -- F n is zero-free on closedBall z₀ r (since r < ε)
  have hFn_ne : ∀ z ∈ closedBall z₀ r, F n z ≠ 0 := by
    intro z hz
    exact h_no_zero z (by rw [← dist_eq_norm]; linarith [mem_closedBall.mp hz])
  -- ‖F n z₀‖ < m/3
  have hFn_z₀ : ‖F n z₀‖ < m / 3 := by
    have := hNn z₀ (Metric.mem_closedBall_self (le_of_lt hr_pos))
    rwa [dist_eq_norm, hfz₀, zero_sub, norm_neg] at this
  -- ‖F n‖ ≥ 2m/3 on sphere
  have hFn_sphere : ∀ z ∈ Metric.sphere z₀ r, 2 * m / 3 ≤ ‖F n z‖ := by
    intro z hz
    have h1 := hNn z (Metric.sphere_subset_closedBall hz)
    rw [dist_eq_norm] at h1
    have h2 : m ≤ ‖f z‖ := hz_min_le hz
    have h3 := norm_sub_norm_le (f z) (F n z)
    linarith
  -- Min modulus via max modulus on 1/(F n) → ‖F n z₀‖ ≥ 2m/3 → contradiction
  have h_inv_dcl : DiffContOnCl ℂ (fun z => (F n z)⁻¹) (Metric.ball z₀ r) :=
    ((hF_holo n).mono hball_sub |>.inv hFn_ne).diffContOnCl_ball Subset.rfl
  have h_bdd_inv : ∀ z ∈ frontier (Metric.ball z₀ r),
      ‖(F n z)⁻¹‖ ≤ (2 * m / 3)⁻¹ := by
    intro z hz
    rw [norm_inv]
    exact inv_anti₀ (by linarith) (hFn_sphere z (frontier_ball_subset_sphere hz))
  have h_max := Complex.norm_le_of_forall_mem_frontier_norm_le
    Metric.isBounded_ball h_inv_dcl h_bdd_inv
    (subset_closure (Metric.mem_ball_self hr_pos))
  rw [norm_inv] at h_max
  have hFn_pos : 0 < ‖F n z₀‖ :=
    norm_pos_iff.mpr (hFn_ne z₀ (Metric.mem_closedBall_self (le_of_lt hr_pos)))
  linarith [(inv_le_inv₀ hFn_pos (by linarith)).mp h_max]

end SymSeq.Hurwitz
