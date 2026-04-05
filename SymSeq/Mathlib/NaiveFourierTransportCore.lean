import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Complex.Exponential
import SymSeq.Mathlib.PolyaPositiveKernel

/-!
# Raw Fourier/Volterra formulas for the naive weighted model

This file introduces the concrete objects that appear in the notes for the
naive Fourier-image route: the weighted carrier measure `ν_ψ`, the exponential
evaluation kernel, and the raw Volterra/transport formulas on function level.

These are not yet bundled as bounded operators on `L²(ν_ψ)`; the point here is
to put the concrete formulas on disk in a reusable Lean module.
-/

set_option autoImplicit false

noncomputable section

namespace SymSeq.NaiveFourierTransportCore

open Complex MeasureTheory Real SymSeq.PolyaPositiveKernel

/-- The positive weighted carrier measure `dν_ψ(u) = ψ(u) du`. -/
def carrierMeasure (ψ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun u => ENNReal.ofReal (ψ u)

/-- The concrete `L²(ν_ψ)` space for the naive Fourier-image model. -/
abbrev weightedL2 (ψ : ℝ → ℝ) := MeasureTheory.Lp ℂ 2 (carrierMeasure ψ)

/-- The scalar density `ρ_μ(v) = Ψ_μ(v) / 2` from the notes. -/
def naiveRho (μ : ℝ) (v : ℝ) : ℝ := heatedCarrier μ v / 2

theorem naiveRho_nonneg (μ : ℝ) (hμ : 0 < μ) (v : ℝ) : 0 ≤ naiveRho μ v := by
  unfold naiveRho
  have hhc : 0 ≤ heatedCarrier μ v := heatedCarrier_nonneg μ hμ v
  linarith

theorem naiveRho_pos (μ : ℝ) (hμ : 0 < μ) (v : ℝ) : 0 < naiveRho μ v := by
  unfold naiveRho
  have hhc : 0 < heatedCarrier μ v := heatedCarrier_pos μ hμ v
  linarith

/-- The exponential evaluation kernel `u ↦ e^{-iau}`. -/
def kernelFn (a : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (-Complex.I * a * (u : ℂ))

/-- The raw Fourier transform against `ν_ψ`. -/
def rawTransform (ψ : ℝ → ℝ) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, kernelFn z u * f u ∂ carrierMeasure ψ

/--
The raw Volterra kernel from the notes, before any boundedness proof on
`L²(ν_μ)`.
-/
def rawVolterraCore (ρ : ℝ → ℝ) (a : ℂ) (f : ℝ → ℂ) (v : ℝ) : ℂ :=
  if 0 < v then
    -Complex.I * ((ρ v : ℂ)⁻¹) *
      ∫ u in Set.Ici v, Complex.exp (-Complex.I * a * ((u - v : ℝ) : ℂ)) * f u * (ρ u : ℂ)
  else if v < 0 then
    Complex.I * ((ρ v : ℂ)⁻¹) *
      ∫ u in Set.Iic v, Complex.exp (-Complex.I * a * ((u - v : ℝ) : ℂ)) * f u * (ρ u : ℂ)
  else
    0

/-- The raw transport formula `U_a = I + (a - \bar a) V_a`. -/
def rawTransportCore (ρ : ℝ → ℝ) (a : ℂ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun v => f v + (a - starRingEnd ℂ a) * rawVolterraCore ρ a f v

@[simp] theorem rawTransportCore_apply (ρ : ℝ → ℝ) (a : ℂ) (f : ℝ → ℂ) (v : ℝ) :
    rawTransportCore ρ a f v = f v + (a - starRingEnd ℂ a) * rawVolterraCore ρ a f v := by
  rfl

/--
The raw profile `G_{ρ,β}` appearing in the defect kernel formula from the
notes.
-/
def rawDefectProfile (ρ : ℝ → ℝ) (β y : ℝ) : ℂ :=
  (((2 * β * Real.exp (-2 * β * y) / ρ y) +
    (4 * β ^ 2 * ∫ t in Set.Icc (0 : ℝ) y, Real.exp (-2 * β * t) / ρ t)) : ℝ)

@[simp] theorem rawDefectProfile_zero (ρ : ℝ → ℝ) (β : ℝ) :
    rawDefectProfile ρ β 0 = ((2 * β / ρ 0 : ℝ) : ℂ) := by
  simp [rawDefectProfile]

theorem rawDefectProfile_ne_zero_of_head_term_gt_origin
    {ρ : ℝ → ℝ} {β t : ℝ}
    (hρ_pos : ∀ y ∈ Set.Icc (0 : ℝ) t, 0 < ρ y)
    (hhead : 2 * β / ρ 0 < 2 * β * Real.exp (-2 * β * t) / ρ t) :
    rawDefectProfile ρ β t ≠ rawDefectProfile ρ β 0 := by
  have hInt_nonneg :
      0 ≤ ∫ y in Set.Icc (0 : ℝ) t, Real.exp (-2 * β * y) / ρ y := by
    refine MeasureTheory.setIntegral_nonneg measurableSet_Icc ?_
    intro y hy
    exact div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (hρ_pos y hy))
  have hterm_ge :
      2 * β * Real.exp (-2 * β * t) / ρ t ≤
        (2 * β * Real.exp (-2 * β * t) / ρ t) +
          (4 * β ^ 2 * ∫ y in Set.Icc (0 : ℝ) t, Real.exp (-2 * β * y) / ρ y) := by
    have hβsq : 0 ≤ 4 * β ^ 2 := by positivity
    nlinarith
  have hlt_real :
      (2 * β / ρ 0 : ℝ) <
        (2 * β * Real.exp (-2 * β * t) / ρ t) +
          (4 * β ^ 2 * ∫ y in Set.Icc (0 : ℝ) t, Real.exp (-2 * β * y) / ρ y) :=
    lt_of_lt_of_le hhead hterm_ge
  intro heq
  have hEqReal :
      ((2 * β * Real.exp (-2 * β * t) / ρ t) +
        (4 * β ^ 2 * ∫ y in Set.Icc (0 : ℝ) t, Real.exp (-2 * β * y) / ρ y) : ℝ) =
      (2 * β / ρ 0 : ℝ) := by
    exact Complex.ofReal_inj.mp (by simpa [rawDefectProfile] using heq)
  linarith

theorem head_term_gt_origin_of_rho_lt_origin_exp_decay
    {ρ : ℝ → ℝ} {β t : ℝ} (hβ : 0 < β)
    (hρ0 : 0 < ρ 0) (hρt : 0 < ρ t)
    (hsmall : ρ t < Real.exp (-2 * β * t) * ρ 0) :
    2 * β / ρ 0 < 2 * β * Real.exp (-2 * β * t) / ρ t := by
  field_simp [ne_of_gt hρ0, ne_of_gt hρt]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hsmall

/--
The raw positive-half defect kernel
`e^{i\bar a v - iau} G_{ρ,Im(a)}(min(u,v))` from theorem 4 in the notes.
-/
def rawPositiveDefectKernel (ρ : ℝ → ℝ) (a : ℂ) (v u : ℝ) : ℂ :=
  Complex.exp (Complex.I * (starRingEnd ℂ a) * (v : ℂ) - Complex.I * a * (u : ℂ)) *
    rawDefectProfile ρ a.im (min u v)

/-- Pointwise demodulation by the phase `e^{-i\bar a v}`. -/
def demodulate (a : ℂ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) where
  toFun F := fun v => Complex.exp (-Complex.I * (starRingEnd ℂ a) * (v : ℂ)) * F v
  map_add' F G := by
    ext v
    simp [mul_add]
  map_smul' c F := by
    ext v
    simp [mul_assoc, mul_left_comm, mul_comm]

@[simp] theorem demodulate_apply (a : ℂ) (F : ℝ → ℂ) (v : ℝ) :
    demodulate a F v = Complex.exp (-Complex.I * (starRingEnd ℂ a) * (v : ℂ)) * F v := by
  rfl

theorem demodulate_rawPositiveDefectKernel_apply
    (ρ : ℝ → ℝ) (a : ℂ) (r v : ℝ) :
    demodulate a (fun u => rawPositiveDefectKernel ρ a u r) v =
      Complex.exp (-Complex.I * a * (r : ℂ)) * rawDefectProfile ρ a.im (min r v) := by
  calc
    demodulate a (fun u => rawPositiveDefectKernel ρ a u r) v
        = Complex.exp (-Complex.I * (starRingEnd ℂ a) * (v : ℂ)) *
            (Complex.exp (Complex.I * (starRingEnd ℂ a) * (v : ℂ) -
              Complex.I * a * (r : ℂ)) * rawDefectProfile ρ a.im (min r v)) := by
              simp [demodulate, rawPositiveDefectKernel, mul_assoc]
    _ = (Complex.exp (-Complex.I * (starRingEnd ℂ a) * (v : ℂ)) *
            Complex.exp (Complex.I * (starRingEnd ℂ a) * (v : ℂ) -
              Complex.I * a * (r : ℂ))) * rawDefectProfile ρ a.im (min r v) := by
            ring
    _ = Complex.exp ((-Complex.I * (starRingEnd ℂ a) * (v : ℂ)) +
            (Complex.I * (starRingEnd ℂ a) * (v : ℂ) - Complex.I * a * (r : ℂ))) *
          rawDefectProfile ρ a.im (min r v) := by
            rw [← Complex.exp_add]
    _ = Complex.exp (-Complex.I * a * (r : ℂ)) * rawDefectProfile ρ a.im (min r v) := by
          congr 1
          ring_nf

/-- Specialization of the raw density to the heated carrier model. -/
def heatedCarrierMeasure (μ : ℝ) : Measure ℝ := carrierMeasure (heatedCarrier μ)

/-- The concrete `L²(ν_μ)` space for the heated carrier. -/
abbrev heatedCarrierL2 (μ : ℝ) := weightedL2 (heatedCarrier μ)

/-- The raw Volterra kernel for the heated carrier. -/
def heatedCarrierVolterraCore (μ : ℝ) (a : ℂ) (f : ℝ → ℂ) : ℝ → ℂ :=
  rawVolterraCore (naiveRho μ) a f

/-- The raw transport operator for the heated carrier. -/
def heatedCarrierTransportCore (μ : ℝ) (a : ℂ) (f : ℝ → ℂ) : ℝ → ℂ :=
  rawTransportCore (naiveRho μ) a f

/-- The raw defect profile for the heated carrier model. -/
def heatedCarrierDefectProfile (μ β y : ℝ) : ℂ :=
  rawDefectProfile (naiveRho μ) β y

theorem heatedCarrierDefectProfile_ne_zero_of_head_term_gt_origin
    {μ β t : ℝ} (hμ : 0 < μ)
    (hhead : 2 * β / naiveRho μ 0 < 2 * β * Real.exp (-2 * β * t) / naiveRho μ t) :
    heatedCarrierDefectProfile μ β t ≠ heatedCarrierDefectProfile μ β 0 := by
  exact rawDefectProfile_ne_zero_of_head_term_gt_origin
    (fun y hy => naiveRho_pos μ hμ y)
    hhead

theorem heatedCarrier_head_term_gt_origin_of_decay
    {μ β t : ℝ} (hμ : 0 < μ) (hβ : 0 < β)
    (hsmall : heatedCarrier μ t < Real.exp (-2 * β * t) * heatedCarrier μ 0) :
    2 * β / naiveRho μ 0 < 2 * β * Real.exp (-2 * β * t) / naiveRho μ t := by
  apply head_term_gt_origin_of_rho_lt_origin_exp_decay hβ
  · exact naiveRho_pos μ hμ 0
  · exact naiveRho_pos μ hμ t
  · unfold naiveRho
    nlinarith [hsmall]

/-- The raw positive-half defect kernel for the heated carrier model. -/
def heatedCarrierPositiveDefectKernel (μ : ℝ) (a : ℂ) (v u : ℝ) : ℂ :=
  rawPositiveDefectKernel (naiveRho μ) a v u

end SymSeq.NaiveFourierTransportCore
