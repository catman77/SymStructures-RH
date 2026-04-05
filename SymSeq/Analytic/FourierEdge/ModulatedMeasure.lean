import Mathlib.Data.Real.Basic
import SymSeq.Analytic.SharpPair.NoSharpLehmer

/-!
# Fourier-Edge Modulated Measures

This file defines the basic measure-like objects used on the Fourier-edge side
of the barrier argument. A modulated measure is encoded by its density and phase
components, together with the combined total observable.
-/

namespace SymSeq

structure ModulatedMeasure where
  density : ℝ → ℝ
  phase : ℝ → ℝ

def modulated_measure_total (ω : ModulatedMeasure) : ℝ → ℝ :=
  fun ξ => ω.density ξ + ω.phase ξ

end SymSeq
