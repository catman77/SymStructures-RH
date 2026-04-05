import SymSeq.Mathlib.DeBrangesCriterion

/-!
# Abstract transport package for the de Branges route

This file packages the operator-theoretic reduction from the project notes in a
form that can later be instantiated by a concrete Fourier/cosine transform.
The point is to make the remaining input precise: one needs a transport
operator `U_a`, a kernel vector `k_a`, and a rank-one defect statement for
`U_a† U_a - I`.
-/

set_option autoImplicit false

noncomputable section

namespace SymSeq.DeBrangesTransport

open Complex Submodule SymSeq.DeBrangesCriterion

variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The standard de Branges multiplier attached to `a ∈ ℂ₊`. -/
def multiplier (a z : ℂ) : ℂ := (z - starRingEnd ℂ a) / (z - a)

/-- Pointwise multiplication by the de Branges multiplier. -/
def applyMultiplier (a : ℂ) (F : ℂ → ℂ) : ℂ → ℂ :=
  fun z => multiplier a z * F z

/--
Abstract transport data for the de Branges route.

`transform` is the Fourier/cosine-side map, `kernelVec a` is the evaluation
vector at `a`, and `transport a` is the operator that should implement the
multiplier action on functions vanishing at `a`.
-/
structure TransportData where
  transform : E → ℂ → ℂ
  kernelVec : ℂ → E
  transport : ℂ → E →L[ℂ] E
  eval_eq_inner : ∀ a f, transform f a = ⟪f, kernelVec a⟫
  transport_of_zero : ∀ a, 0 < a.im → ∀ f, transform f a = 0 →
    transform (transport a f) = applyMultiplier a (transform f)

namespace TransportData

variable (data : TransportData (E := E))

/-- Vanishing at `a` is exactly orthogonality to the evaluation vector `k_a`. -/
theorem transform_eq_zero_iff_mem_orthogonal (a : ℂ) (f : E) :
    data.transform f a = 0 ↔ f ∈ (ℂ ∙ data.kernelVec a)ᗮ := by
  rw [data.eval_eq_inner, Submodule.mem_orthogonal_singleton_iff_inner_left]

/-- The transport operator realizes the de Branges multiplier on vanishing data. -/
theorem transport_eq_multiplier_of_mem_orthogonal
    {a : ℂ} (ha : 0 < a.im) {f : E}
    (hf : f ∈ (ℂ ∙ data.kernelVec a)ᗮ) :
    data.transform (data.transport a f) = applyMultiplier a (data.transform f) := by
  apply data.transport_of_zero a ha
  exact (data.transform_eq_zero_iff_mem_orthogonal a f).2 hf

/--
If `transport a` is isometric on the orthogonal complement of `k_a`, then the
de Branges norm-preservation step holds for all functions vanishing at `a`.
-/
theorem norm_eq_of_zero_of_isometric_on_orthogonal
    (hIso : ∀ a, 0 < a.im → ∀ x ∈ (ℂ ∙ data.kernelVec a)ᗮ,
      ‖data.transport a x‖ = ‖x‖)
    {a : ℂ} (ha : 0 < a.im) {f : E} (hf : data.transform f a = 0) :
    ‖data.transport a f‖ = ‖f‖ := by
  exact hIso a ha f ((data.transform_eq_zero_iff_mem_orthogonal a f).1 hf)

/--
Combined transport statement: vanishing at `a` implies multiplier closure and
norm preservation once `transport a` is isometric on `k_a^⊥`.
-/
theorem transport_package_of_isometric_on_orthogonal
    (hIso : ∀ a, 0 < a.im → ∀ x ∈ (ℂ ∙ data.kernelVec a)ᗮ,
      ‖data.transport a x‖ = ‖x‖)
    {a : ℂ} (ha : 0 < a.im) {f : E} (hf : data.transform f a = 0) :
    data.transform (data.transport a f) = applyMultiplier a (data.transform f) ∧
      ‖data.transport a f‖ = ‖f‖ := by
  constructor
  · exact data.transport_of_zero a ha f hf
  · exact data.norm_eq_of_zero_of_isometric_on_orthogonal hIso ha hf

section Complete

variable [CompleteSpace E]

/--
Rank-one defect package for the transport operators.

This is the exact operator-theoretic input isolated in theorem 5 of the notes.
-/
def HasRankOneDefect : Prop :=
  ∀ a, 0 < a.im →
    defectOperator (data.transport a) (data.kernelVec a) ∈ (ℂ ∙ data.kernelVec a) ∧
      ∀ x ∈ ((ℂ ∙ data.kernelVec a) : Submodule ℂ E)ᗮ,
        defectOperator (data.transport a) x = 0

/-- Rank-one defect implies isometry on the vanishing subspace. -/
theorem norm_eq_of_zero_of_hasRankOneDefect
    (hDefect : data.HasRankOneDefect)
    {a : ℂ} (ha : 0 < a.im) {f : E} (hf : data.transform f a = 0) :
    ‖data.transport a f‖ = ‖f‖ := by
  rcases hDefect a ha with ⟨hk, hZero⟩
  have hfOrth : f ∈ (ℂ ∙ data.kernelVec a)ᗮ :=
    (data.transform_eq_zero_iff_mem_orthogonal a f).1 hf
  exact norm_eq_of_mem_orthogonal_of_defect_apply_mem_span_singleton
    (U := data.transport a) (k := data.kernelVec a) hk hZero hfOrth

/--
The full theorem-5 style package: rank-one defect gives the transport identity
and norm preservation for every vanishing vector.
-/
theorem transport_package_of_hasRankOneDefect
    (hDefect : data.HasRankOneDefect)
    {a : ℂ} (ha : 0 < a.im) {f : E} (hf : data.transform f a = 0) :
    data.transform (data.transport a f) = applyMultiplier a (data.transform f) ∧
      ‖data.transport a f‖ = ‖f‖ := by
  constructor
  · exact data.transport_of_zero a ha f hf
  · exact data.norm_eq_of_zero_of_hasRankOneDefect hDefect ha hf

end Complete

end TransportData

end SymSeq.DeBrangesTransport
