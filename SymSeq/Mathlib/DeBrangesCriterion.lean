import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Abstract defect-operator criteria for the de Branges route

This file isolates the Hilbert-space core of the rank-one defect strategy
described in the project notes. The statements here are abstract: they do not
yet construct a de Branges space, but they formalize the operator-theoretic
criterion that one needs before specializing to the cosine-transform setting.
-/

set_option autoImplicit false

noncomputable section

namespace SymSeq.DeBrangesCriterion

open Submodule

variable {𝕜 E : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/--
If a symmetric operator has range in `K`, then it annihilates `Kᗮ`.

This is the abstract implication used in the de Branges strategy: a rank-one
defect forces exact isometry on the orthogonal complement of the defect vector.
-/
theorem eq_zero_of_mem_orthogonal_of_range_le
    {K : Submodule 𝕜 E} {T : E →L[𝕜] E}
    (hT : (T : E →ₗ[𝕜] E).IsSymmetric) (hRange : T.range ≤ K) {x : E}
    (hx : x ∈ Kᗮ) : T x = 0 := by
  have hxx : ⟪x, T (T x)⟫ = 0 := by
    exact (K.mem_orthogonal' x).1 hx (T (T x)) (hRange ⟨T x, rfl⟩)
  have hself : ⟪T x, T x⟫ = 0 := by
    simpa using (hT x (T x)).trans hxx
  exact inner_self_eq_zero.mp hself

/--
Conversely, if `T` preserves `K` and vanishes on `Kᗮ`, then the range of `T`
 is contained in `K`.
-/
theorem range_le_of_zero_on_orthogonal
    {K : Submodule 𝕜 E} [K.HasOrthogonalProjection] {T : E →L[𝕜] E}
    (hTK : ∀ x ∈ K, T x ∈ K)
    (hZero : ∀ x ∈ Kᗮ, T x = 0) : T.range ≤ K := by
  intro y hy
  rcases hy with ⟨x, rfl⟩
  rcases K.exists_add_mem_mem_orthogonal x with ⟨u, huK, v, hvK, rfl⟩
  have hu : T u ∈ K := hTK u huK
  have hv : T v = 0 := hZero v hvK
  simpa [map_add, hv] using hu

/--
For a symmetric operator preserving `K`, the two formulations of a rank-one
defect criterion are equivalent.
-/
theorem range_le_iff_zero_on_orthogonal
    {K : Submodule 𝕜 E} [K.HasOrthogonalProjection] {T : E →L[𝕜] E}
    (hT : (T : E →ₗ[𝕜] E).IsSymmetric)
    (hTK : ∀ x ∈ K, T x ∈ K) :
    T.range ≤ K ↔ ∀ x ∈ Kᗮ, T x = 0 := by
  refine ⟨fun hRange x hx => eq_zero_of_mem_orthogonal_of_range_le hT hRange hx,
    range_le_of_zero_on_orthogonal hTK⟩

/--
To check invariance of a one-dimensional subspace, it suffices to check the
generator.
-/
theorem mapsTo_span_singleton_of_apply_mem_span_singleton
    {T : E →L[𝕜] E} {k : E} (hk : T k ∈ (𝕜 ∙ k : Submodule 𝕜 E)) :
    ∀ x ∈ (𝕜 ∙ k : Submodule 𝕜 E), T x ∈ (𝕜 ∙ k : Submodule 𝕜 E) := by
  intro x hx
  rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
  simpa [map_smul] using Submodule.smul_mem (𝕜 ∙ k : Submodule 𝕜 E) c hk

/--
Rank-one version of the abstract criterion: for a symmetric operator it is
enough to understand the line `𝕜 ∙ k` and its orthogonal complement.
-/
theorem range_le_span_singleton_iff_zero_on_orthogonal
    {T : E →L[𝕜] E} {k : E}
    (hT : (T : E →ₗ[𝕜] E).IsSymmetric) (hk : T k ∈ (𝕜 ∙ k : Submodule 𝕜 E)) :
    T.range ≤ (𝕜 ∙ k : Submodule 𝕜 E) ↔ ∀ x ∈ ((𝕜 ∙ k : Submodule 𝕜 E)ᗮ), T x = 0 := by
  let K : Submodule 𝕜 E := 𝕜 ∙ k
  have hTK : ∀ x ∈ K, T x ∈ K :=
    mapsTo_span_singleton_of_apply_mem_span_singleton hk
  simpa [K] using (range_le_iff_zero_on_orthogonal (K := K) hT hTK)

/--
One-directional rank-one criterion in the form most convenient for concrete
defect computations.
-/
theorem range_le_span_singleton_of_apply_mem_of_zero_on_orthogonal
    {T : E →L[𝕜] E} {k : E}
    (hT : (T : E →ₗ[𝕜] E).IsSymmetric) (hk : T k ∈ (𝕜 ∙ k : Submodule 𝕜 E))
    (hZero : ∀ x ∈ ((𝕜 ∙ k : Submodule 𝕜 E)ᗮ), T x = 0) :
    T.range ≤ (𝕜 ∙ k : Submodule 𝕜 E) := by
  exact (range_le_span_singleton_iff_zero_on_orthogonal hT hk).2 hZero

section Complete

variable [CompleteSpace E]

/-- The defect operator attached to `U` is `U†U - I`. -/
def defectOperator (U : E →L[𝕜] E) : E →L[𝕜] E :=
  U.adjoint ∘L U - ContinuousLinearMap.id 𝕜 E

@[simp] theorem defectOperator_apply (U : E →L[𝕜] E) (x : E) :
    defectOperator U x = U.adjoint (U x) - x := by
  rfl

/-- The defect operator is symmetric. -/
theorem defectOperator_isSymmetric (U : E →L[𝕜] E) :
    (defectOperator U : E →ₗ[𝕜] E).IsSymmetric := by
  intro x y
  calc
    ⟪defectOperator U x, y⟫ = ⟪U.adjoint (U x), y⟫ - ⟪x, y⟫ := by
      simp [defectOperator, inner_sub_left]
    _ = ⟪U x, U y⟫ - ⟪x, y⟫ := by
      rw [U.adjoint_inner_left]
    _ = ⟪x, U.adjoint (U y)⟫ - ⟪x, y⟫ := by
      rw [← U.adjoint_inner_right]
    _ = ⟪x, defectOperator U y⟫ := by
      simp [defectOperator, inner_sub_right]

/--
Singleton-span form of the defect criterion from theorem 5 in the project
notes.
-/
theorem defect_range_le_span_singleton_iff_zero_on_orthogonal
    {U : E →L[𝕜] E} {k : E}
    (hk : defectOperator U k ∈ (𝕜 ∙ k : Submodule 𝕜 E)) :
    (defectOperator U).range ≤ (𝕜 ∙ k : Submodule 𝕜 E) ↔
      ∀ x ∈ ((𝕜 ∙ k : Submodule 𝕜 E)ᗮ), defectOperator U x = 0 := by
  exact range_le_span_singleton_iff_zero_on_orthogonal
    (T := defectOperator U) (k := k) (defectOperator_isSymmetric U) hk

/--
If the defect operator of `U` has range in `K`, then `U` is an isometry on the
orthogonal complement `Kᗮ`.
-/
theorem norm_eq_of_mem_orthogonal_of_defect_range_le
    {K : Submodule 𝕜 E} {U : E →L[𝕜] E}
    (hRange : (defectOperator U).range ≤ K) {x : E} (hx : x ∈ Kᗮ) :
    ‖U x‖ = ‖x‖ := by
  have hZero : defectOperator U x = 0 :=
    eq_zero_of_mem_orthogonal_of_range_le (defectOperator_isSymmetric U) hRange hx
  have hZero' : U.adjoint (U x) - x = 0 := by
    simpa [defectOperator] using hZero
  have hFix : U.adjoint (U x) = x := by
    exact sub_eq_zero.mp hZero'
  have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    calc
      ‖U x‖ ^ 2 = RCLike.re ⟪x, U.adjoint (U x)⟫ := by
        simpa using U.apply_norm_sq_eq_inner_adjoint_right x
      _ = RCLike.re ⟪x, x⟫ := by simp [hFix]
      _ = ‖x‖ ^ 2 := by rw [inner_self_eq_norm_sq]
  have hsq' : ‖U x‖ = ‖x‖ ∨ ‖U x‖ = -‖x‖ := by
    exact sq_eq_sq_iff_eq_or_eq_neg.mp <| by simpa [pow_two] using hsq
  rcases hsq' with hEq | hEq
  · exact hEq
  · have hUx_nonneg : 0 ≤ ‖U x‖ := norm_nonneg _
    have hx_nonneg : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith

/--
Concrete rank-one defect package: if `Dk` stays on the defect line and `D`
vanishes on its orthogonal complement, then `U` is isometric there.
-/
theorem norm_eq_of_mem_orthogonal_of_defect_apply_mem_span_singleton
    {U : E →L[𝕜] E} {k : E}
    (hk : defectOperator U k ∈ (𝕜 ∙ k : Submodule 𝕜 E))
    (hZero : ∀ x ∈ ((𝕜 ∙ k : Submodule 𝕜 E)ᗮ), defectOperator U x = 0)
    {x : E} (hx : x ∈ ((𝕜 ∙ k : Submodule 𝕜 E)ᗮ)) :
    ‖U x‖ = ‖x‖ := by
  have hRange : (defectOperator U).range ≤ (𝕜 ∙ k : Submodule 𝕜 E) :=
    (defect_range_le_span_singleton_iff_zero_on_orthogonal (U := U) (k := k) hk).2 hZero
  exact norm_eq_of_mem_orthogonal_of_defect_range_le hRange hx

end Complete

end SymSeq.DeBrangesCriterion
