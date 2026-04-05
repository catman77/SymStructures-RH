import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Heat-Kernel Scratch File

This file is a lightweight experimental module for direct computations with a
Gaussian heat kernel. It contains small sanity checks for formulas used later in
the more structured heat-flow development.
-/

open Complex MeasureTheory Real

set_option autoImplicit false

noncomputable def myHeatKernel (t : ℝ) (z : ℂ) : ℂ :=
  if t ≤ 0 then 0
  else (Complex.ofReal (4 * Real.pi * t))⁻¹ *
    Complex.exp (-(z ^ 2) / (Complex.ofReal (4 * t)))

-- Test 1: norm of heat kernel for real w
example (t : ℝ) (ht : 0 < t) (w : ℝ) :
    ‖myHeatKernel t ↑w‖ = (4 * Real.pi * t)⁻¹ * rexp (-w ^ 2 / (4 * t)) := by
  simp only [myHeatKernel, not_le.mpr ht, ite_false]
  rw [norm_mul, norm_inv, Complex.norm_exp,
      Complex.norm_of_nonneg (show (0 : ℝ) ≤ 4 * Real.pi * t from by positivity)]
  congr 1
  -- Goal: Re(-(↑w ^ 2) / ↑(4 * t)) = -(w ^ 2 / (4 * t))
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_div,
    Complex.ofReal_re]

-- Test 2: AM-GM bound: B|w| - w²/(4t) ≤ 2tB² - w²/(8t)
-- Key: the difference equals (4tB - |w|)²/(8t) ≥ 0
example (B w : ℝ) (t : ℝ) (ht : 0 < t) :
    B * |w| - w ^ 2 / (4 * t) ≤ 2 * t * B ^ 2 - w ^ 2 / (8 * t) := by
  rw [← sub_nonneg]
  have : 2 * t * B ^ 2 - w ^ 2 / (8 * t) - (B * |w| - w ^ 2 / (4 * t))
     = (4 * t * B - |w|) ^ 2 / (8 * t) := by field_simp; nlinarith [sq_abs w]
  rw [this]
  positivity

-- Test 3: Gaussian integrability with shift
example (c : ℝ) (hc : 0 < c) :
    MeasureTheory.Integrable (fun w : ℝ => rexp (-c * w ^ 2)) volume :=
  integrable_exp_neg_mul_sq hc
