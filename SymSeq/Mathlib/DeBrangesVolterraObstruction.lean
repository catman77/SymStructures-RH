import SymSeq.Mathlib.DeBrangesVolterra
import SymSeq.Mathlib.VolterraMinKernelObstruction

/-!
# Volterra min-kernel obstruction theorems

This file links the generic rank-one defect criterion for Volterra transport
data with the min-kernel witness mechanism extracted from the explicit defect
kernel computations in the notes.
-/

set_option autoImplicit false

noncomputable section

namespace SymSeq.DeBrangesVolterraObstruction

open Complex Submodule SymSeq.DeBrangesCriterion SymSeq.DeBrangesTransport
open SymSeq.DeBrangesVolterra SymSeq.VolterraMinKernelObstruction

variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace VolterraTransportData

variable (data : DeBrangesVolterra.VolterraTransportData (E := E))

/--
If `D.range ≤ ℂ ∙ k`, then after any linear encoding `Φ` the encoded defect
range lies in the encoded line `ℂ ∙ Φ(k)`.
-/
theorem map_defect_range_le_span_singleton
    {a : ℂ} (ha : 0 < a.im) (hDefect : data.toTransportData.HasRankOneDefect)
    (Φ : E →ₗ[ℂ] (ℝ → ℂ)) :
    (Φ.comp (defectOperator (data.transport a)).toLinearMap).range ≤
      (ℂ ∙ Φ (data.kernelVec a) : Submodule ℂ (ℝ → ℂ)) := by
  have hRange :=
    DeBrangesVolterra.VolterraTransportData.defect_range_le_span_singleton_of_hasRankOneDefect
      (data := data) hDefect ha
  intro y hy
  rcases hy with ⟨x, rfl⟩
  have hxmem : defectOperator (data.transport a) x ∈
      (ℂ ∙ data.kernelVec a : Submodule ℂ E) := hRange ⟨x, rfl⟩
  rcases Submodule.mem_span_singleton.mp hxmem with ⟨c, hc⟩
  refine Submodule.mem_span_singleton.mpr ?_
  refine ⟨c, ?_⟩
  simpa using congrArg Φ hc

/--
An encoded min-kernel witness for the defect operator contradicts the rank-one
defect criterion.
-/
theorem not_hasRankOneDefect_of_encoded_minKernelWitness
    {a : ℂ} (ha : 0 < a.im)
    (Φ : E →ₗ[ℂ] (ℝ → ℂ))
    (w : MinKernelWitness (Φ.comp (defectOperator (data.transport a)).toLinearMap))
    (hk : Φ (data.kernelVec a) = minKernelSection w.profile w.s) :
    ¬ data.toTransportData.HasRankOneDefect := by
  intro hDefect
  have hRange :=
    map_defect_range_le_span_singleton (data := data) ha hDefect Φ
  have hMapped : (Φ.comp (defectOperator (data.transport a)).toLinearMap).range ≤
      (ℂ ∙ minKernelSection w.profile w.s : Submodule ℂ (ℝ → ℂ)) := by
    simpa [hk] using hRange
  exact range_not_le_span_singleton_of_minKernelWitness w hMapped

/--
Corollary in witness form: an encoded min-kernel witness yields an explicit
off-line defect witness and hence obstructs the naive de Branges route.
-/
theorem naive_route_obstructed_of_encoded_minKernelWitness
    {a : ℂ} (ha : 0 < a.im)
    (Φ : E →ₗ[ℂ] (ℝ → ℂ))
    (w : MinKernelWitness (Φ.comp (defectOperator (data.transport a)).toLinearMap))
    (hk : Φ (data.kernelVec a) = minKernelSection w.profile w.s) :
    ¬ data.toTransportData.HasRankOneDefect :=
  not_hasRankOneDefect_of_encoded_minKernelWitness (data := data) ha Φ w hk

end VolterraTransportData

end SymSeq.DeBrangesVolterraObstruction
