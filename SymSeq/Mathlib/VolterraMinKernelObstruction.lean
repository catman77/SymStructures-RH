import SymSeq.Mathlib.DeBrangesVolterra

/-!
# Min-kernel obstruction lemmas

This file formalizes the elementary linear-algebra core of the infinite-rank
obstruction from the notes: sections of the form `v ↦ G(min v t)` cannot all lie
in one line once `G` takes two distinct values on an increasing pair.
-/

set_option autoImplicit false

noncomputable section

namespace SymSeq.VolterraMinKernelObstruction

open Submodule

/-- The section `v ↦ G(min v t)` appearing in the defect kernel argument. -/
def minKernelSection (G : ℝ → ℂ) (t : ℝ) : ℝ → ℂ :=
  fun v => G (min v t)

@[simp] theorem minKernelSection_apply (G : ℝ → ℂ) (t v : ℝ) :
    minKernelSection G t v = G (min v t) := by
  rfl

@[simp] theorem minKernelSection_self (G : ℝ → ℂ) (t : ℝ) :
    minKernelSection G t t = G t := by
  simp [minKernelSection]

theorem minKernelSection_of_lt (G : ℝ → ℂ) {s t : ℝ} (hst : s < t) :
    minKernelSection G s t = G s := by
  simp [minKernelSection, min_eq_right (le_of_lt hst)]

/--
Data witnessing that the range of a linear map contains two distinct min-kernel
sections.
-/
structure MinKernelWitness {X : Type*} [AddCommGroup X] [Module ℂ X]
    (T : X →ₗ[ℂ] (ℝ → ℂ)) where
  profile : ℝ → ℂ
  s : ℝ
  t : ℝ
  hst : s < t
  hneq : profile t ≠ profile s
  hs_mem : minKernelSection profile s ∈ T.range
  ht_mem : minKernelSection profile t ∈ T.range

theorem minKernelSection_not_mem_span_singleton
    (G : ℝ → ℂ) {s t : ℝ} (hst : s < t) (hGt : G t ≠ G s) :
    minKernelSection G t ∉ (ℂ ∙ minKernelSection G s : Submodule ℂ (ℝ → ℂ)) := by
  intro hmem
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have hs_eval : c * G s = G s := by
    have hs := congrFun hc s
    simpa [minKernelSection, min_eq_left (le_of_lt hst)] using hs
  have ht_eval : c * G s = G t := by
    have ht := congrFun hc t
    simpa [minKernelSection, min_eq_right (le_of_lt hst)] using ht
  by_cases hs0 : G s = 0
  · have : G t = 0 := by simpa [hs0] using ht_eval.symm
    exact hGt (by simpa [hs0] using this)
  · have hc_one : c = 1 := by
      apply mul_right_cancel₀ hs0
      simpa [one_mul] using hs_eval
    have : G t = G s := by
      simpa [hc_one, one_mul] using ht_eval.symm
    exact hGt this

/--
If a linear map contains two distinct min-kernel sections in its range, then
its range cannot be contained in the span of the first one.
-/
theorem range_not_le_span_singleton_of_minKernelWitness
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    {T : X →ₗ[ℂ] (ℝ → ℂ)} (w : MinKernelWitness T) :
    ¬ T.range ≤ (ℂ ∙ minKernelSection w.profile w.s : Submodule ℂ (ℝ → ℂ)) := by
  intro hRange
  have hmem : minKernelSection w.profile w.t ∈ (ℂ ∙ minKernelSection w.profile w.s : Submodule ℂ (ℝ → ℂ)) :=
    hRange w.ht_mem
  exact minKernelSection_not_mem_span_singleton w.profile w.hst w.hneq hmem

/--
Hence the second min-kernel section itself is an off-line range witness.
-/
theorem exists_off_line_range_witness_of_minKernelWitness
  {X : Type*} [AddCommGroup X] [Module ℂ X]
  {T : X →ₗ[ℂ] (ℝ → ℂ)} (w : MinKernelWitness T) :
    ∃ x, T x ∉ (ℂ ∙ minKernelSection w.profile w.s : Submodule ℂ (ℝ → ℂ)) := by
  rcases w.ht_mem with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  simpa [hx] using minKernelSection_not_mem_span_singleton w.profile w.hst w.hneq

end SymSeq.VolterraMinKernelObstruction
