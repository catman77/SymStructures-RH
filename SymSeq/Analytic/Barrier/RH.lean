import Mathlib.NumberTheory.LSeries.RiemannZeta
import SymSeq.Analytic.Barrier.Assembly
import SymSeq.Analytic.Barrier.Consequences
import SymSeq.Analytic.Barrier.DocsEndpointRoute
import SymSeq.Analytic.Barrier.EndpointRoute
import SymSeq.Analytic.Barrier.LocalEdgeRigidity

/-!
# Barrier Route to RH

This file contains the RH-facing endpoint of the barrier machine. It exposes
both the conditional barrier theorem over an explicit rigidity package and the
docs-side concrete theorem obtained from the `Z_sym` route data.
-/

namespace SymSeq

/-! ## 1. Abstract RH endpoint over explicit rigidity data -/

/--
 Conditional barrier lambda endpoint from an explicit edge-phase-rigidity package.
-/
theorem conditional_lambda_seqq_eq_zero
    {Λ : ℝ}
    (hΛ_nonneg : 0 <= Λ)
    (hyp : EdgePhaseRigidityHypotheses Λ) :
    Λ = 0 :=
  no_sharp_lehmer_reduction hΛ_nonneg hyp.toC6C7SharpPairHypotheses
    (pinched_exclusion_contradiction hyp.pinched_exclusion_data_hyp)

/--
Conditional RH endpoint from an explicit edge-phase-rigidity package.

This is the smallest abstract RH-facing wrapper around the barrier machine:
the rigidity package proves `Λ = 0`, and the supplied equivalence
`RiemannHypothesis ↔ Λ = 0` converts that zero-parameter statement into RH.
-/
theorem conditional_riemann_hypothesis_of_explicit_edge_package
    {Λ : ℝ}
    (hΛ_nonneg : 0 <= Λ)
    (hRh : RiemannHypothesis ↔ Λ = 0)
    (hyp : EdgePhaseRigidityHypotheses Λ) :
    RiemannHypothesis := by
  exact hRh.2 (conditional_lambda_seqq_eq_zero hΛ_nonneg hyp)

/--
Conditional RH endpoint using the background-rigidity assumption shell.

This is the abstract barrier theorem in the transport-facing API: once the
background rigidity package supplies the pinched-lattice contradiction, the
equivalence `RiemannHypothesis ↔ Λ = 0` turns the barrier conclusion into RH.
-/
theorem conditional_riemann_hypothesis_of_background_rigidity_assumptions
    {Λ : ℝ}
    (hΛ_nonneg : 0 <= Λ)
    (hRh : RiemannHypothesis ↔ Λ = 0)
    (localHyp : C6C7SharpPairHypotheses Λ)
    (transportData : FourierEdgeBackgroundRigidityAssumptions) :
    RiemannHypothesis :=
  hRh.2 <|
    no_sharp_lehmer_reduction hΛ_nonneg localHyp
      (pinched_exclusion_contradiction_of_background_rigidity_data transportData)

/--
Concrete-sharp-pair specialization of the background-rigidity RH endpoint.
-/
theorem conditional_riemann_hypothesis_of_concrete_background_rigidity_assumptions
    {Λ : ℝ}
    (hΛ_nonneg : 0 <= Λ)
    (hRh : RiemannHypothesis ↔ Λ = 0)
    (localHyp : C6C7ConcreteSharpPairHypotheses Λ)
    (transportData : FourierEdgeBackgroundRigidityAssumptions) :
    RiemannHypothesis :=
  conditional_riemann_hypothesis_of_background_rigidity_assumptions
    hΛ_nonneg hRh localHyp.toC6C7SharpPairHypotheses transportData

/--
Witness-form variant of the abstract background-rigidity RH endpoint.
-/
theorem conditional_riemann_hypothesis_of_background_rigidity_witness_assumptions
    {Λ : ℝ}
    (hΛ_nonneg : 0 <= Λ)
    (hRh : RiemannHypothesis ↔ Λ = 0)
    (localHyp : C6C7SharpPairHypotheses Λ)
    (transportData : FourierEdgeBackgroundRigidityWitnessAssumptions) :
    RiemannHypothesis :=
  hRh.2 <|
    no_sharp_lehmer_reduction hΛ_nonneg localHyp
      (pinched_exclusion_contradiction_of_background_rigidity_witness_data transportData)

/--
Concrete-sharp-pair specialization of the witness-form RH endpoint.
-/
theorem conditional_riemann_hypothesis_of_concrete_background_rigidity_witness_assumptions
    {Λ : ℝ}
    (hΛ_nonneg : 0 <= Λ)
    (hRh : RiemannHypothesis ↔ Λ = 0)
    (localHyp : C6C7ConcreteSharpPairHypotheses Λ)
    (transportData : FourierEdgeBackgroundRigidityWitnessAssumptions) :
    RiemannHypothesis :=
  conditional_riemann_hypothesis_of_background_rigidity_witness_assumptions
    hΛ_nonneg hRh localHyp.toC6C7SharpPairHypotheses transportData

/-! ## 2. Concrete transport and reduction packages -/

/--
Program-data version of the conditional RH endpoint.

This is the preferred theorem-level interface for the transport layer after the
md steps have been internalized into `FourierEdgeBackgroundRigidityProgramData`.
-/
theorem conditional_riemann_hypothesis_of_background_rigidity_program
    {Λ : ℝ}
    (hΛ_nonneg : 0 <= Λ)
    (hRh : RiemannHypothesis ↔ Λ = 0)
    (localHyp : C6C7SharpPairHypotheses Λ)
    (transportData : FourierEdgeBackgroundRigidityProgramData) :
    RiemannHypothesis :=
  hRh.2 <|
    no_sharp_lehmer_reduction hΛ_nonneg localHyp
      (pinched_exclusion_contradiction_of_background_rigidity_program_data transportData)

/--
Concrete-sharp-pair specialization of the program-data RH endpoint.
-/
theorem conditional_riemann_hypothesis_of_concrete_background_rigidity_program
    {Λ : ℝ}
    (hΛ_nonneg : 0 <= Λ)
    (hRh : RiemannHypothesis ↔ Λ = 0)
    (localHyp : C6C7ConcreteSharpPairHypotheses Λ)
    (transportData : FourierEdgeBackgroundRigidityProgramData) :
    RiemannHypothesis :=
  conditional_riemann_hypothesis_of_background_rigidity_program
    hΛ_nonneg hRh localHyp.toC6C7SharpPairHypotheses transportData

/--
Combines concrete heat-side reduction data with the abstract program surface.

This is the handoff point between the heat-flow normalization layer and the
transport/barrier layer: the concrete reduction package contributes
`lambda_nonneg` and `RiemannHypothesis ↔ Λ = 0`, while the program data
provides the rigidity contradiction that forces `Λ = 0`.
-/
theorem conditional_riemann_hypothesis_of_concrete_reduction_data_and_program
    (reductionData : ConcreteRiemannHypothesisReductionData)
    (localHyp : C6C7SharpPairHypotheses reductionData.lambda_seqq)
    (transportData : FourierEdgeBackgroundRigidityProgramData) :
    RiemannHypothesis :=
  conditional_riemann_hypothesis_of_background_rigidity_program
    reductionData.lambda_nonneg
    reductionData.rh_characterization
    localHyp
    transportData

/--
Endpoint theorem using the concrete md transport endpoint package.
-/
theorem conditional_riemann_hypothesis_of_concrete_reduction_data_and_md_transport
    (reductionData : ConcreteRiemannHypothesisReductionData)
    (localHyp : C6C7SharpPairHypotheses reductionData.lambda_seqq)
    (transportData : ConcreteMdTransportEndpointData) :
    RiemannHypothesis :=
  conditional_riemann_hypothesis_of_concrete_reduction_data_and_program
    reductionData
    localHyp
    (FourierEdgeBackgroundRigidityProgramData.ofConcreteMdTransportEndpointData transportData)

/--
Same endpoint, but stated on the lower md transport layer before endpoint
packaging.
-/
theorem conditional_riemann_hypothesis_of_concrete_reduction_data_and_md_transport_layer
    (reductionData : ConcreteRiemannHypothesisReductionData)
    (localHyp : C6C7SharpPairHypotheses reductionData.lambda_seqq)
    (transportData : ConcreteMdTransportLayerData) :
    RiemannHypothesis :=
  conditional_riemann_hypothesis_of_concrete_reduction_data_and_md_transport
    reductionData
    localHyp
    transportData.toEndpointData

/--
`Z_sym`-native version of the concrete reduction-plus-transport RH endpoint.

This is the theorem-level route used by the docs-side endpoint packages: it
starts from the concrete `Z_sym` lambda data and theory data rather than from
the already-converted reduction package.
-/
theorem conditional_riemann_hypothesis_of_zsym_lambda_data_and_md_transport_layer
    (reductionData : ConcreteLambdaSeqqData)
    (theoryData : ConcreteLambdaSeqqTheoryData reductionData.toValueData)
    (localHyp : C6C7SharpPairHypotheses reductionData.lambda_seqq)
    (transportData : ConcreteMdTransportLayerData) :
    RiemannHypothesis :=
  conditional_riemann_hypothesis_of_concrete_reduction_data_and_md_transport_layer
    (ConcreteRiemannHypothesisReductionData.ofZSymLambdaData reductionData theoryData)
    localHyp
    transportData

/-! ## 3. Final docs-side RH theorem -/

/--
The final RH theorem exposed by the repository.

All remaining external analytic content is isolated in the explicit bridge
`XiZeroPolyaBridge`; once that bridge is supplied, the concrete docs-side route
packages every downstream step needed to conclude the Riemann Hypothesis.
-/
theorem riemannHypothesis
    (hBridge : DeBruijnTheorem13.XiZeroPolyaBridge) : RiemannHypothesis :=
  riemann_hypothesis_from_zsym_zero_lambda_concrete_value_data_docs hBridge

end SymSeq
