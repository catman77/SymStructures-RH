import Mathlib.NumberTheory.LSeries.RiemannZeta
import SymSeq.Models.ZSymPrime.CompletedKernel
import SymSeq.Analytic.HeatFlow.Base
import SymSeq.Analytic.Barrier.RH

/-!
# Example: The Riemann Object

This file packages a tiny example object whose value is read off from the
concrete completed kernel. It acts as a sanity-check bridge between the toy
`Z_sym` completed model and the heat-flow interface.
-/

namespace SymSeq

structure RiemannObject where
  parameter : Nat

def RiemannObject.value (obj : RiemannObject) : Nat :=
  completed_kernel_zsym obj.parameter

theorem example_riemann_object_traces_completed_kernel (obj : RiemannObject) :
    obj.value = completed_kernel_zsym obj.parameter := by
  rfl

theorem example_riemann_object_traces_concrete_heat_flow_realization
    (obj : RiemannObject) :
    obj.value = zsym_concrete_heat_flow_realization.heatFlowObject obj.parameter := by
  change completed_kernel_zsym obj.parameter =
    zsym_concrete_heat_flow_realization.heatFlowObject obj.parameter
  exact zsym_completed_object_equals_heat_flow_model obj.parameter

theorem example_riemann_object_respects_rh_model
    {Λ : ℝ}
    (hΛ_nonneg : 0 <= Λ)
    (hRh : RiemannHypothesis ↔ Λ = 0)
    (hyp : EdgePhaseRigidityHypotheses Λ) :
    RiemannHypothesis :=
  conditional_riemann_hypothesis_of_explicit_edge_package hΛ_nonneg hRh hyp

theorem example_riemann_object_reduces_mathlib_rh
    {Λ : ℝ}
    (hΛ_nonneg : 0 <= Λ)
    (hRh : RiemannHypothesis ↔ Λ = 0)
    (hyp : EdgePhaseRigidityHypotheses Λ) :
    RiemannHypothesis :=
  conditional_riemann_hypothesis_of_explicit_edge_package hΛ_nonneg hRh hyp

end SymSeq
