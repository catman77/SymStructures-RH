import SymSeq.Mathlib.DeBrangesTransport

/-!
# Volterra-form transport data and obstruction criteria

This file records the specific `U_a = I + (a - \bar a) V_a` shape appearing in
the naive Fourier-image route. It also packages simple negative criteria showing
when such a transport package cannot satisfy the rank-one defect condition.
-/

set_option autoImplicit false

noncomputable section

namespace SymSeq.DeBrangesVolterra

open Complex Submodule SymSeq.DeBrangesCriterion SymSeq.DeBrangesTransport

variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/--
Abstract Volterra-form transport data for the naive Fourier-image model.

This names the extra operator `V_a` from the notes and records the identity
`U_a = I + (a - \bar a) V_a`.
-/
structure VolterraTransportData extends TransportData (E := E) where
  volterra : ℂ → E →L[ℂ] E
  transport_eq_volterra : ∀ a,
    transport a = ContinuousLinearMap.id ℂ E +
      (a - starRingEnd ℂ a) • volterra a

namespace VolterraTransportData

variable (data : VolterraTransportData (E := E))

/-- The explicit `U_a = I + (a - \bar a) V_a` formula. -/
theorem transport_eq_volterra_form (a : ℂ) :
    data.transport a = ContinuousLinearMap.id ℂ E +
      (a - starRingEnd ℂ a) • data.volterra a :=
  data.transport_eq_volterra a

section Complete

variable [CompleteSpace E]

/--
A direct obstruction on the orthogonal complement already rules out the
rank-one defect condition.
-/
def HasOrthogonalDefectWitness : Prop :=
  ∃ a, 0 < a.im ∧ ∃ x ∈ ((ℂ ∙ data.kernelVec a) : Submodule ℂ E)ᗮ,
    defectOperator (data.transport a) x ≠ 0

theorem not_hasRankOneDefect_of_hasOrthogonalDefectWitness
    (hWitness : data.HasOrthogonalDefectWitness) :
    ¬ data.toTransportData.HasRankOneDefect := by
  intro hDefect
  rcases hWitness with ⟨a, ha, x, hx, hx_ne⟩
  rcases hDefect a ha with ⟨_, hZero⟩
  exact hx_ne (hZero x hx)

/--
Equivalent line-image consequence of the rank-one defect criterion for a fixed
parameter `a`.
-/
theorem defect_range_le_span_singleton_of_hasRankOneDefect
    (hDefect : data.toTransportData.HasRankOneDefect) {a : ℂ} (ha : 0 < a.im) :
    (defectOperator (data.transport a)).range ≤ (ℂ ∙ data.kernelVec a : Submodule ℂ E) := by
  rcases hDefect a ha with ⟨hk, hZero⟩
  exact range_le_span_singleton_of_apply_mem_of_zero_on_orthogonal
    (T := defectOperator (data.transport a))
    (k := data.kernelVec a)
    (defectOperator_isSymmetric (data.transport a)) hk hZero

/--
Any defect image escaping the line `ℂ ∙ k_a` contradicts the rank-one defect
criterion.
-/
def HasOffLineDefectWitness : Prop :=
  ∃ a, 0 < a.im ∧ ∃ x,
    defectOperator (data.transport a) x ∉ (ℂ ∙ data.kernelVec a : Submodule ℂ E)

theorem not_hasRankOneDefect_of_hasOffLineDefectWitness
    (hWitness : data.HasOffLineDefectWitness) :
    ¬ data.toTransportData.HasRankOneDefect := by
  intro hDefect
  rcases hWitness with ⟨a, ha, x, hx⟩
  have hRange := data.defect_range_le_span_singleton_of_hasRankOneDefect hDefect ha
  exact hx (hRange ⟨x, rfl⟩)

end Complete

end VolterraTransportData

end SymSeq.DeBrangesVolterra
