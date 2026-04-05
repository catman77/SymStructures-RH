import SymSeq.Mathlib.DeBrangesVolterraObstruction
import SymSeq.Mathlib.NaiveFourierTransportCore

/-!
# Packaged obstruction data for the naive Volterra route

This file packages the last abstract step in variant 2.

1. `EncodedMinKernelData` stores the linear encoding `Φ` together with an
   encoded min-kernel witness for a fixed defect operator.
2. `RawDefectProfileWitnessData` specializes this to the explicit profile
   `rawDefectProfile` from the notes.

These structures do not yet prove that the naive Fourier-image space has such a
witness, but they reduce the remaining work to constructing one concrete datum.
-/

set_option autoImplicit false

noncomputable section

namespace SymSeq.NaiveVolterraObstruction

open Complex SymSeq.DeBrangesCriterion SymSeq.DeBrangesTransport
open SymSeq.DeBrangesVolterra SymSeq.DeBrangesVolterraObstruction
open SymSeq.VolterraMinKernelObstruction SymSeq.NaiveFourierTransportCore

variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace VolterraTransportData

variable (data : DeBrangesVolterra.VolterraTransportData (E := E))

structure HeatedCarrierKernelFamilyData (μ : ℝ) (a : ℂ) where
  Ψ : E →ₗ[ℂ] (ℝ → ℂ)
  x : ℝ → E
  kernelVec_eq : Ψ (data.kernelVec a) = fun v => heatedCarrierPositiveDefectKernel μ a v 0
  defect_eq_kernel : ∀ r,
    Ψ (defectOperator (data.transport a) (x r)) = fun v => heatedCarrierPositiveDefectKernel μ a v r

def heatedCarrierKernelFamilyDataOf
    {μ : ℝ} {a : ℂ} (Ψ : E →ₗ[ℂ] (ℝ → ℂ)) (x : ℝ → E)
    (kernelVec_eq : Ψ (data.kernelVec a) = fun v => heatedCarrierPositiveDefectKernel μ a v 0)
    (defect_eq_kernel : ∀ r,
      Ψ (defectOperator (data.transport a) (x r)) = fun v => heatedCarrierPositiveDefectKernel μ a v r) :
    HeatedCarrierKernelFamilyData (data := data) μ a where
  Ψ := Ψ
  x := x
  kernelVec_eq := kernelVec_eq
  defect_eq_kernel := defect_eq_kernel

/--
Data for applying the encoded min-kernel obstruction theorem to a fixed
Volterra transport package.
-/
structure EncodedMinKernelData where
  a : ℂ
  ha : 0 < a.im
  Φ : E →ₗ[ℂ] (ℝ → ℂ)
  witness : MinKernelWitness (Φ.comp (defectOperator (data.transport a)).toLinearMap)
  kernel_eq : Φ (data.kernelVec a) = minKernelSection witness.profile witness.s

theorem not_hasRankOneDefect_of_encodedMinKernelData
    (w : EncodedMinKernelData (data := data)) :
    ¬ data.toTransportData.HasRankOneDefect := by
  exact VolterraTransportData.naive_route_obstructed_of_encoded_minKernelWitness
    (data := data) w.ha w.Φ w.witness w.kernel_eq

/--
Raw witness data specialized to the explicit profile `rawDefectProfile ρ (Im a)`.
-/
structure RawDefectProfileWitnessData (ρ : ℝ → ℝ) where
  a : ℂ
  ha : 0 < a.im
  Φ : E →ₗ[ℂ] (ℝ → ℂ)
  s : ℝ
  t : ℝ
  hst : s < t
  hneq : rawDefectProfile ρ a.im t ≠ rawDefectProfile ρ a.im s
  kernel_eq : Φ (data.kernelVec a) = minKernelSection (rawDefectProfile ρ a.im) s
  hs_mem :
    minKernelSection (rawDefectProfile ρ a.im) s ∈
      (Φ.comp (defectOperator (data.transport a)).toLinearMap).range
  ht_mem :
    minKernelSection (rawDefectProfile ρ a.im) t ∈
      (Φ.comp (defectOperator (data.transport a)).toLinearMap).range

/-- Build raw witness data directly from the explicit theorem-4 style inputs. -/
def rawDefectProfileWitnessDataOf
    {ρ : ℝ → ℝ} {a : ℂ} (ha : 0 < a.im) (Φ : E →ₗ[ℂ] (ℝ → ℂ))
    {s t : ℝ} (hst : s < t)
    (hneq : rawDefectProfile ρ a.im t ≠ rawDefectProfile ρ a.im s)
    (kernel_eq : Φ (data.kernelVec a) = minKernelSection (rawDefectProfile ρ a.im) s)
    (hs_mem :
      minKernelSection (rawDefectProfile ρ a.im) s ∈
        (Φ.comp (defectOperator (data.transport a)).toLinearMap).range)
    (ht_mem :
      minKernelSection (rawDefectProfile ρ a.im) t ∈
        (Φ.comp (defectOperator (data.transport a)).toLinearMap).range) :
    RawDefectProfileWitnessData (data := data) ρ where
  a := a
  ha := ha
  Φ := Φ
  s := s
  t := t
  hst := hst
  hneq := hneq
  kernel_eq := kernel_eq
  hs_mem := hs_mem
  ht_mem := ht_mem

def RawDefectProfileWitnessData.toEncodedMinKernelData
  {ρ : ℝ → ℝ} (w : RawDefectProfileWitnessData (data := data) ρ) :
  EncodedMinKernelData (data := data) where
  a := w.a
  ha := w.ha
  Φ := w.Φ
  witness :=
    { profile := rawDefectProfile ρ w.a.im
      s := w.s
      t := w.t
      hst := w.hst
      hneq := w.hneq
      hs_mem := w.hs_mem
      ht_mem := w.ht_mem }
  kernel_eq := w.kernel_eq

theorem not_hasRankOneDefect_of_rawDefectProfileWitnessData
    {ρ : ℝ → ℝ} (w : RawDefectProfileWitnessData (data := data) ρ) :
    ¬ data.toTransportData.HasRankOneDefect := by
  exact not_hasRankOneDefect_of_encodedMinKernelData (data := data) w.toEncodedMinKernelData

/--
Direct variant-2 obstruction theorem in terms of explicit raw defect-profile
sections.
-/
theorem not_hasRankOneDefect_of_rawDefectProfile_sections
    {ρ : ℝ → ℝ} {a : ℂ} (ha : 0 < a.im) (Φ : E →ₗ[ℂ] (ℝ → ℂ))
    {s t : ℝ} (hst : s < t)
    (hneq : rawDefectProfile ρ a.im t ≠ rawDefectProfile ρ a.im s)
    (kernel_eq : Φ (data.kernelVec a) = minKernelSection (rawDefectProfile ρ a.im) s)
    (hs_mem :
      minKernelSection (rawDefectProfile ρ a.im) s ∈
        (Φ.comp (defectOperator (data.transport a)).toLinearMap).range)
    (ht_mem :
      minKernelSection (rawDefectProfile ρ a.im) t ∈
        (Φ.comp (defectOperator (data.transport a)).toLinearMap).range) :
    ¬ data.toTransportData.HasRankOneDefect := by
  exact not_hasRankOneDefect_of_rawDefectProfileWitnessData (data := data)
    (rawDefectProfileWitnessDataOf (data := data) ha Φ hst hneq kernel_eq hs_mem ht_mem)

/--
Variant-2 obstruction when the encoded defect range contains every raw
min-section and one can find a later point where the profile changes.
-/
theorem not_hasRankOneDefect_of_rawDefectProfile_tail_nonconst
    {ρ : ℝ → ℝ} {a : ℂ} (ha : 0 < a.im) (Φ : E →ₗ[ℂ] (ℝ → ℂ))
    {s : ℝ}
    (kernel_eq : Φ (data.kernelVec a) = minKernelSection (rawDefectProfile ρ a.im) s)
    (h_range : ∀ r,
      minKernelSection (rawDefectProfile ρ a.im) r ∈
        (Φ.comp (defectOperator (data.transport a)).toLinearMap).range)
    (h_nonconst : ∃ t, s < t ∧ rawDefectProfile ρ a.im t ≠ rawDefectProfile ρ a.im s) :
    ¬ data.toTransportData.HasRankOneDefect := by
  rcases h_nonconst with ⟨t, hst, hneq⟩
  exact not_hasRankOneDefect_of_rawDefectProfile_sections (data := data) ha Φ hst hneq
    kernel_eq (h_range s) (h_range t)

theorem rawDefectProfile_sections_mem_range_of_preimage_family
    {ρ : ℝ → ℝ} {a : ℂ} (Φ : E →ₗ[ℂ] (ℝ → ℂ)) (x : ℝ → E)
    (hx : ∀ r,
      Φ (defectOperator (data.transport a) (x r)) =
        minKernelSection (rawDefectProfile ρ a.im) r) :
    ∀ r,
      minKernelSection (rawDefectProfile ρ a.im) r ∈
        (Φ.comp (defectOperator (data.transport a)).toLinearMap).range := by
  intro r
  refine ⟨x r, ?_⟩
  simpa using hx r

/-- Heated-carrier specialization of the raw defect-profile witness package. -/
abbrev HeatedCarrierDefectProfileWitnessData (μ : ℝ) :=
  RawDefectProfileWitnessData (data := data) (naiveRho μ)

theorem not_hasRankOneDefect_of_heatedCarrierDefectProfileWitnessData
    {μ : ℝ} (w : HeatedCarrierDefectProfileWitnessData (data := data) μ) :
    ¬ data.toTransportData.HasRankOneDefect :=
  not_hasRankOneDefect_of_rawDefectProfileWitnessData (data := data) w

/-- Direct heated-carrier specialization of the raw-section obstruction theorem. -/
theorem not_hasRankOneDefect_of_heatedCarrierDefectProfile_sections
    {μ : ℝ} {a : ℂ} (ha : 0 < a.im) (Φ : E →ₗ[ℂ] (ℝ → ℂ))
    {s t : ℝ} (hst : s < t)
    (hneq : heatedCarrierDefectProfile μ a.im t ≠ heatedCarrierDefectProfile μ a.im s)
    (kernel_eq : Φ (data.kernelVec a) = minKernelSection (heatedCarrierDefectProfile μ a.im) s)
    (hs_mem :
      minKernelSection (heatedCarrierDefectProfile μ a.im) s ∈
        (Φ.comp (defectOperator (data.transport a)).toLinearMap).range)
    (ht_mem :
      minKernelSection (heatedCarrierDefectProfile μ a.im) t ∈
        (Φ.comp (defectOperator (data.transport a)).toLinearMap).range) :
    ¬ data.toTransportData.HasRankOneDefect := by
  exact not_hasRankOneDefect_of_rawDefectProfile_sections (data := data) ha Φ hst hneq kernel_eq hs_mem ht_mem

/--
Heated-carrier specialization with theorem-6 style assumptions: all encoded
min-sections lie in the defect range, and the defect profile changes at some
later point.
-/
theorem not_hasRankOneDefect_of_heatedCarrierDefectProfile_tail_nonconst
    {μ : ℝ} {a : ℂ} (ha : 0 < a.im) (Φ : E →ₗ[ℂ] (ℝ → ℂ))
    {s : ℝ}
    (kernel_eq : Φ (data.kernelVec a) = minKernelSection (heatedCarrierDefectProfile μ a.im) s)
    (h_range : ∀ r,
      minKernelSection (heatedCarrierDefectProfile μ a.im) r ∈
        (Φ.comp (defectOperator (data.transport a)).toLinearMap).range)
    (h_nonconst : ∃ t, s < t ∧ heatedCarrierDefectProfile μ a.im t ≠ heatedCarrierDefectProfile μ a.im s) :
    ¬ data.toTransportData.HasRankOneDefect := by
  exact not_hasRankOneDefect_of_rawDefectProfile_tail_nonconst (data := data) ha Φ kernel_eq h_range h_nonconst

theorem heatedCarrierDefectProfile_sections_mem_range_of_preimage_family
    {μ : ℝ} {a : ℂ} (Φ : E →ₗ[ℂ] (ℝ → ℂ)) (x : ℝ → E)
    (hx : ∀ r,
      Φ (defectOperator (data.transport a) (x r)) =
        minKernelSection (heatedCarrierDefectProfile μ a.im) r) :
    ∀ r,
      minKernelSection (heatedCarrierDefectProfile μ a.im) r ∈
        (Φ.comp (defectOperator (data.transport a)).toLinearMap).range := by
  exact rawDefectProfile_sections_mem_range_of_preimage_family
    (data := data) (ρ := naiveRho μ) (a := a) Φ x hx

theorem rawDefectProfile_sections_mem_range_of_kernel_family
    {ρ : ℝ → ℝ} {a : ℂ} (Ψ : E →ₗ[ℂ] (ℝ → ℂ)) (x : ℝ → E)
    (hx : ∀ r,
      Ψ (defectOperator (data.transport a) (x r)) =
        fun v => rawPositiveDefectKernel ρ a v r) :
    ∀ r,
      minKernelSection (rawDefectProfile ρ a.im) r ∈
        (((demodulate a).comp Ψ).comp (defectOperator (data.transport a)).toLinearMap).range := by
  intro r
  have hx' :
      (((demodulate a).comp Ψ).comp (defectOperator (data.transport a)).toLinearMap) (x r) =
        fun v => Complex.exp (-Complex.I * a * (r : ℂ)) * rawDefectProfile ρ a.im (min r v) := by
    ext v
    calc
      (((demodulate a).comp Ψ).comp (defectOperator (data.transport a)).toLinearMap) (x r) v
        = demodulate a (Ψ (defectOperator (data.transport a) (x r))) v := by
            rfl
      _ = demodulate a (fun w => rawPositiveDefectKernel ρ a w r) v := by
            rw [hx r]
      _ = Complex.exp (-Complex.I * a * (r : ℂ)) * rawDefectProfile ρ a.im (min r v) :=
            demodulate_rawPositiveDefectKernel_apply ρ a r v
  refine ⟨Complex.exp (Complex.I * a * (r : ℂ)) • x r, ?_⟩
  ext v
  calc
    (((demodulate a).comp Ψ).comp (defectOperator (data.transport a)).toLinearMap)
        (Complex.exp (Complex.I * a * (r : ℂ)) • x r) v
      = Complex.exp (Complex.I * a * (r : ℂ)) *
          (Complex.exp (-Complex.I * a * (r : ℂ)) * rawDefectProfile ρ a.im (min r v)) := by
            simp [hx', mul_assoc]
    _ = (Complex.exp (Complex.I * a * (r : ℂ)) * Complex.exp (-Complex.I * a * (r : ℂ))) *
          rawDefectProfile ρ a.im (min r v) := by
            ring
    _ = rawDefectProfile ρ a.im (min r v) := by
          have hexp : Complex.exp (Complex.I * a * (r : ℂ)) * Complex.exp (-Complex.I * a * (r : ℂ)) = 1 := by
            rw [← Complex.exp_add]
            have hsum : Complex.I * a * (r : ℂ) + -Complex.I * a * (r : ℂ) = 0 := by
              ring
            rw [hsum, Complex.exp_zero]
          rw [hexp, one_mul]
    _ = minKernelSection (rawDefectProfile ρ a.im) r v := by
          simp [minKernelSection, min_comm]

theorem heatedCarrierDefectProfile_sections_mem_range_of_kernel_family
    {μ : ℝ} {a : ℂ} (Ψ : E →ₗ[ℂ] (ℝ → ℂ)) (x : ℝ → E)
    (hx : ∀ r,
      Ψ (defectOperator (data.transport a) (x r)) =
        fun v => heatedCarrierPositiveDefectKernel μ a v r) :
    ∀ r,
      minKernelSection (heatedCarrierDefectProfile μ a.im) r ∈
        (((demodulate a).comp Ψ).comp (defectOperator (data.transport a)).toLinearMap).range := by
  exact rawDefectProfile_sections_mem_range_of_kernel_family
    (data := data) (ρ := naiveRho μ) (a := a) Ψ x hx

omit [CompleteSpace E] in
theorem heatedCarrier_kernelVec_eq_of_kernel_formula
    {μ : ℝ} {a : ℂ} (Ψ : E →ₗ[ℂ] (ℝ → ℂ))
    (hkernel : Ψ (data.kernelVec a) = fun v => heatedCarrierPositiveDefectKernel μ a v 0) :
    ((demodulate a).comp Ψ) (data.kernelVec a) =
      minKernelSection (heatedCarrierDefectProfile μ a.im) 0 := by
  ext v
  calc
    ((demodulate a).comp Ψ) (data.kernelVec a) v
      = demodulate a (fun w => heatedCarrierPositiveDefectKernel μ a w 0) v := by
          rw [LinearMap.comp_apply, hkernel]
    _ = Complex.exp (-Complex.I * a * (0 : ℂ)) * heatedCarrierDefectProfile μ a.im (min 0 v) := by
          simpa [heatedCarrierPositiveDefectKernel, heatedCarrierDefectProfile] using
            demodulate_rawPositiveDefectKernel_apply (naiveRho μ) a 0 v
    _ = minKernelSection (heatedCarrierDefectProfile μ a.im) 0 v := by
          simp [minKernelSection, min_comm]

/--
Concrete heated-carrier obstruction from a single explicit scalar inequality at
some tail point `t > 0`, together with full min-section range coverage.
-/
theorem not_hasRankOneDefect_of_heatedCarrierDefectProfile_head_term_gt_origin
    {μ : ℝ} (hμ : 0 < μ) {a : ℂ} (ha : 0 < a.im) (Φ : E →ₗ[ℂ] (ℝ → ℂ))
    {t : ℝ} (ht : 0 < t)
    (kernel_eq : Φ (data.kernelVec a) = minKernelSection (heatedCarrierDefectProfile μ a.im) 0)
    (h_range : ∀ r,
      minKernelSection (heatedCarrierDefectProfile μ a.im) r ∈
        (Φ.comp (defectOperator (data.transport a)).toLinearMap).range)
    (hhead : 2 * a.im / naiveRho μ 0 < 2 * a.im * Real.exp (-2 * a.im * t) / naiveRho μ t) :
    ¬ data.toTransportData.HasRankOneDefect := by
  have hneq : heatedCarrierDefectProfile μ a.im t ≠ heatedCarrierDefectProfile μ a.im 0 :=
    heatedCarrierDefectProfile_ne_zero_of_head_term_gt_origin hμ hhead
  exact not_hasRankOneDefect_of_heatedCarrierDefectProfile_tail_nonconst
    (data := data) ha Φ kernel_eq h_range ⟨t, ht, hneq⟩

theorem not_hasRankOneDefect_of_heatedCarrierDefectProfile_preimage_family_and_decay
    {μ : ℝ} (hμ : 0 < μ) {a : ℂ} (ha : 0 < a.im) (Φ : E →ₗ[ℂ] (ℝ → ℂ))
    {t : ℝ} (ht : 0 < t)
    (kernel_eq : Φ (data.kernelVec a) = minKernelSection (heatedCarrierDefectProfile μ a.im) 0)
    (x : ℝ → E)
    (hx : ∀ r,
      Φ (defectOperator (data.transport a) (x r)) =
        minKernelSection (heatedCarrierDefectProfile μ a.im) r)
    (hsmall : SymSeq.PolyaPositiveKernel.heatedCarrier μ t <
      Real.exp (-2 * a.im * t) * SymSeq.PolyaPositiveKernel.heatedCarrier μ 0) :
    ¬ data.toTransportData.HasRankOneDefect := by
  have h_range :=
    heatedCarrierDefectProfile_sections_mem_range_of_preimage_family
      (data := data) (μ := μ) (a := a) Φ x hx
  have hhead :
      2 * a.im / naiveRho μ 0 < 2 * a.im * Real.exp (-2 * a.im * t) / naiveRho μ t :=
    heatedCarrier_head_term_gt_origin_of_decay hμ ha hsmall
  exact not_hasRankOneDefect_of_heatedCarrierDefectProfile_head_term_gt_origin
    (data := data) hμ ha Φ ht kernel_eq h_range hhead

theorem not_hasRankOneDefect_of_heatedCarrierDefectProfile_kernel_family_and_upper_bound
    {μ : ℝ} (hμ : 0 < μ) {a : ℂ} (ha : 0 < a.im) (Ψ : E →ₗ[ℂ] (ℝ → ℂ))
    {t : ℝ} (ht : 0 < t)
    (kernel_eq : ((demodulate a).comp Ψ) (data.kernelVec a) =
      minKernelSection (heatedCarrierDefectProfile μ a.im) 0)
    (x : ℝ → E)
    (hx : ∀ r,
      Ψ (defectOperator (data.transport a) (x r)) =
        fun v => heatedCarrierPositiveDefectKernel μ a v r)
    (hupper :
      2 * Real.pi ^ 2 *
          Real.exp (μ * t ^ 2 + 9 * |t| - Real.pi * Real.exp (4 * |t|)) <
        Real.exp (-2 * a.im * t) * SymSeq.PolyaPositiveKernel.heatedCarrier μ 0) :
    ¬ data.toTransportData.HasRankOneDefect := by
  have hsmall : SymSeq.PolyaPositiveKernel.heatedCarrier μ t <
      Real.exp (-2 * a.im * t) * SymSeq.PolyaPositiveKernel.heatedCarrier μ 0 :=
    SymSeq.PolyaPositiveKernel.heatedCarrier_lt_origin_exp_decay_of_upper_bound_lt μ a.im t hupper
  have h_range :=
    heatedCarrierDefectProfile_sections_mem_range_of_kernel_family
      (data := data) (μ := μ) (a := a) Ψ x hx
  have hhead :
      2 * a.im / naiveRho μ 0 < 2 * a.im * Real.exp (-2 * a.im * t) / naiveRho μ t :=
    heatedCarrier_head_term_gt_origin_of_decay hμ ha hsmall
  exact not_hasRankOneDefect_of_heatedCarrierDefectProfile_head_term_gt_origin
    (data := data) hμ ha ((demodulate a).comp Ψ) ht kernel_eq h_range hhead

theorem not_hasRankOneDefect_of_heatedCarrierKernelFamilyData_and_explicit_upper_bound
    {μ : ℝ} (hμ : 0 < μ) {a : ℂ} (ha : 0 < a.im)
    (family : HeatedCarrierKernelFamilyData (data := data) μ a)
    {t : ℝ} (ht : 0 < t)
    (hupper :
      2 * Real.pi ^ 2 *
          Real.exp (μ * t ^ 2 + 9 * |t| - Real.pi * Real.exp (4 * |t|)) <
        Real.exp (-2 * a.im * t) *
          (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi))) :
    ¬ data.toTransportData.HasRankOneDefect := by
  have hkernel := heatedCarrier_kernelVec_eq_of_kernel_formula
    (data := data) (μ := μ) (a := a) family.Ψ family.kernelVec_eq
  have hsmall : SymSeq.PolyaPositiveKernel.heatedCarrier μ t <
      Real.exp (-2 * a.im * t) * SymSeq.PolyaPositiveKernel.heatedCarrier μ 0 :=
    SymSeq.PolyaPositiveKernel.heatedCarrier_lt_origin_exp_decay_of_explicit_upper_bound_lt μ a.im t hupper
  have h_range :=
    heatedCarrierDefectProfile_sections_mem_range_of_kernel_family
      (data := data) (μ := μ) (a := a) family.Ψ family.x family.defect_eq_kernel
  have hhead :
      2 * a.im / naiveRho μ 0 < 2 * a.im * Real.exp (-2 * a.im * t) / naiveRho μ t :=
    heatedCarrier_head_term_gt_origin_of_decay hμ ha hsmall
  exact not_hasRankOneDefect_of_heatedCarrierDefectProfile_head_term_gt_origin
    (data := data) hμ ha ((demodulate a).comp family.Ψ) ht hkernel h_range hhead

theorem not_hasRankOneDefect_of_heatedCarrierKernelFamilyData_and_log_explicit_upper_bound
    {μ : ℝ} (hμ : 0 < μ) {a : ℂ} (ha : 0 < a.im)
    (family : HeatedCarrierKernelFamilyData (data := data) μ a)
    {t : ℝ} (ht : 0 < t)
    (hlog :
      Real.log (2 * Real.pi ^ 2) + (μ * t ^ 2 + 9 * |t| - Real.pi * Real.exp (4 * |t|)) <
        (-2 * a.im * t) + Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi))) :
    ¬ data.toTransportData.HasRankOneDefect := by
  have hupper :=
    SymSeq.PolyaPositiveKernel.explicit_heatedCarrier_upper_bound_lt_of_log_bound μ a.im t hlog
  exact not_hasRankOneDefect_of_heatedCarrierKernelFamilyData_and_explicit_upper_bound
    (data := data) hμ ha family ht hupper

theorem not_hasRankOneDefect_of_heatedCarrierKernelFamilyData_and_quartic_dominance
    {μ : ℝ} (hμ : 0 < μ) {a : ℂ} (ha : 0 < a.im)
    (family : HeatedCarrierKernelFamilyData (data := data) μ a)
    {t : ℝ} (ht : 0 < t)
    (hquartic :
      Real.log (2 * Real.pi ^ 2) + μ * t ^ 2 + (9 + 2 * a.im) * t -
          Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi)) <
        ((32 : ℝ) / 3) * Real.pi * t ^ 4) :
    ¬ data.toTransportData.HasRankOneDefect := by
  exact not_hasRankOneDefect_of_heatedCarrierKernelFamilyData_and_log_explicit_upper_bound
    (data := data) hμ ha family ht
    (SymSeq.PolyaPositiveKernel.log_explicit_upper_bound_lt_of_quartic_dominance μ a.im t ht.le hquartic)

theorem not_hasRankOneDefect_of_heatedCarrierKernelFamilyData_and_unit_tail_quartic
    {μ : ℝ} (hμ : 0 < μ) {a : ℂ} (ha : 0 < a.im)
    (family : HeatedCarrierKernelFamilyData (data := data) μ a)
    {t : ℝ} (ht : 1 ≤ t)
    (hcoeff :
      (Real.log (2 * Real.pi ^ 2) -
          Real.log (Real.pi * (2 * Real.pi - 3) * Real.exp (-Real.pi))) +
        μ + (9 + 2 * a.im) <
          ((32 : ℝ) / 3) * Real.pi) :
    ¬ data.toTransportData.HasRankOneDefect := by
  exact not_hasRankOneDefect_of_heatedCarrierKernelFamilyData_and_log_explicit_upper_bound
    (data := data) hμ ha family (lt_of_lt_of_le (by norm_num) ht)
    (SymSeq.PolyaPositiveKernel.log_explicit_upper_bound_lt_of_unit_tail_quartic
      μ a.im t ht (le_of_lt hμ) (le_of_lt ha) hcoeff)

theorem not_hasRankOneDefect_of_heatedCarrierKernelFamilyData
    {μ : ℝ} (hμ : 0 < μ) {a : ℂ} (ha : 0 < a.im)
    (family : HeatedCarrierKernelFamilyData (data := data) μ a) :
    ¬ data.toTransportData.HasRankOneDefect := by
  rcases SymSeq.PolyaPositiveKernel.exists_quartic_dominance_tail μ a.im (le_of_lt hμ) (le_of_lt ha) with
    ⟨t, ht, hquartic⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  exact not_hasRankOneDefect_of_heatedCarrierKernelFamilyData_and_quartic_dominance
    (data := data) hμ ha family ht_pos hquartic

end VolterraTransportData

end SymSeq.NaiveVolterraObstruction
