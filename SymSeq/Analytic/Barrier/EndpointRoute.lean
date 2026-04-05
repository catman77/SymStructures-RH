import Mathlib.NumberTheory.LSeries.RiemannZeta
import SymSeq.Analytic.Barrier.Assembly
import SymSeq.Analytic.Barrier.Consequences
import SymSeq.Analytic.Barrier.LocalEdgeRigidity
import SymSeq.Analytic.HeatFlow.Endpoint

/-!
# Barrier Endpoint Route

This file packages the final barrier-side reduction from concrete md-transport
data to the endpoint statement `Λ_SEq = 0`, and then to conditional RH. It is
the routing layer between the local edge-rigidity machinery and the abstract
heat-flow endpoint interface.
-/

namespace SymSeq

/-! ## 1. Forcing `Λ = 0` from concrete md transport data -/

/--
Concrete md transport data forces the heat parameter to vanish.

The proof is the standard barrier pattern in concrete form: if `Λ > 0`, the
transport package produces the local edge-rigidity contradiction, so together
with `0 ≤ Λ` one obtains `Λ = 0`.
-/
theorem lambda_seqq_eq_zero_of_zsym_concrete_md_transport
    {Λ : ℝ}
    (hΛ_nonneg : 0 <= Λ)
    (localHyp : C6C7ConcreteSharpPairHypotheses Λ)
    (transportData : ZSymConcreteMdTransportData Λ localHyp) :
    Λ = 0 := by
  have hnotpos : ¬ 0 < Λ := by
    intro hpos
    exact background_rigidity_law_of_zsym_concrete_md_transport_data
      transportData hpos
  exact le_antisymm (le_of_not_gt hnotpos) hΛ_nonneg

/--
Conditional RH theorem stated directly on the concrete `Z_sym` md transport
package.
-/
theorem conditional_riemann_hypothesis_of_zsym_concrete_md_transport
    (reductionData : ConcreteLambdaSeqqData)
    (theoryData : ConcreteLambdaSeqqTheoryData reductionData.toValueData)
    (localHyp : C6C7ConcreteSharpPairHypotheses reductionData.lambda_seqq)
    (transportData : ZSymConcreteMdTransportData reductionData.lambda_seqq localHyp) :
    RiemannHypothesis :=
  theoryData.rh_iff_lambda_seqq_eq_zero.2 <|
    lambda_seqq_eq_zero_of_zsym_concrete_md_transport
      reductionData.lambda_nonneg
      localHyp
      transportData

/-! ## 2. Positive-branch auxiliary constructions -/

theorem conditional_riemann_hypothesis_of_zsym_newman_scaling_and_md_transport
    (heatData : ZSymNewmanScalingData)
    (heatWitness : ZSymNewmanRHWitness heatData)
    (localHyp : C6C7ConcreteSharpPairHypotheses heatData.lambdaData.lambda_seqq)
    (transportData : ZSymConcreteMdTransportData heatData.lambdaData.lambda_seqq localHyp) :
    RiemannHypothesis :=
  (heat_flow_reduction_Zsym
      heatData.toZSymConcreteHeatReductionData
      (ZSymConcreteHeatTheoryData.ofNewmanRHWitness heatWitness)).2 <|
    lambda_seqq_eq_zero_of_zsym_concrete_md_transport
      heatData.lambdaData.lambda_nonneg
      localHyp
      transportData

def lambda_pos_implies_sharp_critical_pairs_of_value_data
    (reductionData : ConcreteLambdaSeqqValueData)
    (localHyp : C6C7ConcreteSharpPairHypotheses reductionData.lambda_seqq)
    (hpos : 0 < reductionData.lambda_seqq) :
    StrongLehmerData reductionData.lambda_seqq :=
  Lambda_positive_implies_strong_lehmer_data localHyp hpos

def arithmetic_profile_of_value_data_positive_branch
    (reductionData : ConcreteLambdaSeqqValueData)
    (localHyp : C6C7ConcreteSharpPairHypotheses reductionData.lambda_seqq)
    (hpos : 0 < reductionData.lambda_seqq) :
    ArithmeticSideProfile
      ((lambda_pos_implies_sharp_critical_pairs_of_value_data reductionData localHyp hpos).seq) :=
  (lambda_pos_implies_sharp_critical_pairs_of_value_data reductionData localHyp hpos).profile

theorem local_arithmetic_profile_of_value_data_positive_branch
    (reductionData : ConcreteLambdaSeqqValueData)
    (localHyp : C6C7ConcreteSharpPairHypotheses reductionData.lambda_seqq)
    (hpos : 0 < reductionData.lambda_seqq) :
    LocalArithmeticAsymptotics
      (arithmetic_profile_of_value_data_positive_branch reductionData localHyp hpos) :=
  (lambda_pos_implies_sharp_critical_pairs_of_value_data reductionData localHyp hpos).localArithmetic

def midpoint_decomposition_of_value_data_positive_branch
    (reductionData : ConcreteLambdaSeqqValueData)
    (localHyp : C6C7ConcreteSharpPairHypotheses reductionData.lambda_seqq)
    (hpos : 0 < reductionData.lambda_seqq) :
    ExplicitMidpointDecomposition
      ((lambda_pos_implies_sharp_critical_pairs_of_value_data reductionData localHyp hpos).seq) :=
  explicit_midpoint_decomposition_of_concrete_C6 localHyp hpos

theorem midpoint_asymptotics_of_value_data_positive_branch
    (reductionData : ConcreteLambdaSeqqValueData)
    (localHyp : C6C7ConcreteSharpPairHypotheses reductionData.lambda_seqq)
    (hpos : 0 < reductionData.lambda_seqq) :
    MidpointAsymptotics
      ((midpoint_decomposition_of_value_data_positive_branch reductionData localHyp hpos)
        |>.toMidpointDecomposition) := by
  simpa [midpoint_decomposition_of_value_data_positive_branch] using
    explicit_midpoint_asymptotics_of_concrete_C6 localHyp hpos

def midpoint_to_tail_obstruction_of_value_data_positive_branch
    (reductionData : ConcreteLambdaSeqqValueData)
    (localHyp : C6C7ConcreteSharpPairHypotheses reductionData.lambda_seqq)
    (hpos : 0 < reductionData.lambda_seqq) :
    ExplicitTailRigidityObstruction
      ((lambda_pos_implies_sharp_critical_pairs_of_value_data reductionData localHyp hpos).seq) :=
  explicit_tail_obstruction_of_concrete_C6 localHyp hpos

theorem tail_rigidity_of_value_data_positive_branch
    (reductionData : ConcreteLambdaSeqqValueData)
    (localHyp : C6C7ConcreteSharpPairHypotheses reductionData.lambda_seqq)
    (hpos : 0 < reductionData.lambda_seqq) :
    TailRigidityPrinciple
      ((lambda_pos_implies_sharp_critical_pairs_of_value_data reductionData localHyp hpos).seq) :=
  tail_rigidity_of_concrete_C6C7 localHyp hpos

theorem positive_value_data_branch_contradiction_of_zsym_md_transport_route
    (reductionData : ConcreteLambdaSeqqValueData)
    (sharpData : ZSymConcreteSharpPairRouteData reductionData.lambda_seqq)
    (transportData : ZSymConcreteMdTransportRouteData reductionData.lambda_seqq sharpData)
    (hpos : 0 < reductionData.lambda_seqq) :
    False :=
  local_edge_rigidity_contradiction_of_zsym_concrete_md_transport_route_data transportData hpos

theorem conditional_riemann_hypothesis_of_concrete_lambda_data_and_zsym_md_transport
    (reductionData : ConcreteLambdaSeqqData)
    (theoryData : ConcreteLambdaSeqqTheoryData reductionData.toValueData)
    (localHyp : C6C7ConcreteSharpPairHypotheses reductionData.lambda_seqq)
    (transportData : ZSymConcreteMdTransportData reductionData.lambda_seqq localHyp) :
    RiemannHypothesis :=
  conditional_riemann_hypothesis_of_zsym_concrete_md_transport
    reductionData
    theoryData
    localHyp
    transportData

theorem conditional_riemann_hypothesis_of_value_data_and_zsym_md_transport
    (reductionData : ConcreteLambdaSeqqValueData)
    (theoryData : ConcreteLambdaSeqqTheoryData reductionData)
    (localHyp : C6C7ConcreteSharpPairHypotheses reductionData.lambda_seqq)
    (transportData : ZSymConcreteMdTransportData reductionData.lambda_seqq localHyp) :
    RiemannHypothesis :=
  theoryData.rh_iff_lambda_seqq_eq_zero.2 <|
    lambda_seqq_eq_zero_of_zsym_concrete_md_transport
      reductionData.lambda_nonneg
      localHyp
      transportData

theorem lambda_seqq_eq_zero_of_zsym_concrete_md_transport_route
    {Λ : ℝ}
    (hΛ_nonneg : 0 <= Λ)
    (sharpData : ZSymConcreteSharpPairRouteData Λ)
    (transportData : ZSymConcreteMdTransportRouteData Λ sharpData) :
    Λ = 0 := by
  have hnotpos : ¬ 0 < Λ := by
    intro hpos
    exact local_edge_rigidity_contradiction_of_zsym_concrete_md_transport_route_data
      transportData hpos
  exact le_antisymm (le_of_not_gt hnotpos) hΛ_nonneg

theorem conditional_riemann_hypothesis_of_concrete_lambda_data_and_zsym_md_transport_route
    (reductionData : ConcreteLambdaSeqqData)
    (theoryData : ConcreteLambdaSeqqTheoryData reductionData.toValueData)
    (sharpData : ZSymConcreteSharpPairRouteData reductionData.lambda_seqq)
    (transportData : ZSymConcreteMdTransportRouteData reductionData.lambda_seqq sharpData) :
    RiemannHypothesis :=
  theoryData.rh_iff_lambda_seqq_eq_zero.2 <|
    lambda_seqq_eq_zero_of_zsym_concrete_md_transport_route
      reductionData.lambda_nonneg
      sharpData
      transportData

theorem conditional_riemann_hypothesis_of_value_data_and_zsym_md_transport_route
    (reductionData : ConcreteLambdaSeqqValueData)
    (theoryData : ConcreteLambdaSeqqTheoryData reductionData)
    (sharpData : ZSymConcreteSharpPairRouteData reductionData.lambda_seqq)
    (transportData : ZSymConcreteMdTransportRouteData reductionData.lambda_seqq sharpData) :
    RiemannHypothesis :=
  theoryData.rh_iff_lambda_seqq_eq_zero.2 <|
    lambda_seqq_eq_zero_of_zsym_concrete_md_transport_route
      reductionData.lambda_nonneg
      sharpData
      transportData

theorem conditional_riemann_hypothesis_of_zsym_heat_reduction_and_md_transport
    (heatData : ZSymConcreteHeatReductionData)
    (heatTheory : ZSymConcreteHeatTheoryData heatData)
    (localHyp : C6C7ConcreteSharpPairHypotheses heatData.lambdaData.lambda_seqq)
    (transportData : ZSymConcreteMdTransportData heatData.lambdaData.lambda_seqq localHyp) :
    RiemannHypothesis :=
  (heat_flow_reduction_Zsym heatData heatTheory).2 <|
    lambda_seqq_eq_zero_of_zsym_concrete_md_transport
      heatData.lambdaData.lambda_nonneg
      localHyp
      transportData

/-! ## 3. Route bundles for the endpoint theorem surface -/

/--
Fully bundled concrete route from heat reduction data to md transport data.

This is the most informative route package: it keeps the heat reduction layer,
its theory witness, the concrete local sharp-pair input, and the md transport
data together in one object.
-/
structure ZSymConcreteRiemannRouteData where
  heatData : ZSymConcreteHeatReductionData
  heatTheory : ZSymConcreteHeatTheoryData heatData
  localHyp : C6C7ConcreteSharpPairHypotheses heatData.lambdaData.lambda_seqq
  transportData : ZSymConcreteMdTransportData heatData.lambdaData.lambda_seqq localHyp

structure ZSymConcreteRiemannCompatibilityRouteData where
  reductionData : ConcreteLambdaSeqqData
  theoryData : ConcreteLambdaSeqqTheoryData reductionData.toValueData
  localHyp : C6C7ConcreteSharpPairHypotheses reductionData.lambda_seqq
  transportData : ZSymConcreteMdTransportData reductionData.lambda_seqq localHyp

structure ZSymValueRiemannCompatibilityRouteData where
  reductionData : ConcreteLambdaSeqqValueData
  theoryData : ConcreteLambdaSeqqTheoryData reductionData
  localHyp : C6C7ConcreteSharpPairHypotheses reductionData.lambda_seqq
  transportData : ZSymConcreteMdTransportData reductionData.lambda_seqq localHyp

structure ZSymConcreteRiemannEndpointRouteData where
  reductionData : ConcreteLambdaSeqqData
  theoryData : ConcreteLambdaSeqqTheoryData reductionData.toValueData
  sharpData : ZSymConcreteSharpPairRouteData reductionData.lambda_seqq
  transportData : ZSymConcreteMdTransportRouteData reductionData.lambda_seqq sharpData

structure ZSymConcreteEndpointRouteValueData where
  reductionData : ConcreteLambdaSeqqData
  sharpData : ZSymConcreteSharpPairRouteData reductionData.lambda_seqq
  transportData : ZSymConcreteMdTransportRouteData reductionData.lambda_seqq sharpData

structure ZSymValueRiemannEndpointRouteData where
  reductionData : ConcreteLambdaSeqqValueData
  theoryData : ConcreteLambdaSeqqTheoryData reductionData
  sharpData : ZSymConcreteSharpPairRouteData reductionData.lambda_seqq
  transportData : ZSymConcreteMdTransportRouteData reductionData.lambda_seqq sharpData

structure ZSymValueEndpointRouteValueData where
  reductionData : ConcreteLambdaSeqqValueData
  sharpData : ZSymConcreteSharpPairRouteData reductionData.lambda_seqq
  transportData : ZSymConcreteMdTransportRouteData reductionData.lambda_seqq sharpData

/--
RH extracted from the fully bundled concrete endpoint route.
-/
theorem conditional_riemann_hypothesis_of_zsym_concrete_route
    (route : ZSymConcreteRiemannRouteData) :
    RiemannHypothesis :=
  conditional_riemann_hypothesis_of_zsym_heat_reduction_and_md_transport
    route.heatData
    route.heatTheory
    route.localHyp
    route.transportData

theorem conditional_riemann_hypothesis_of_zsym_concrete_compatibility_route
    (route : ZSymConcreteRiemannCompatibilityRouteData) :
    RiemannHypothesis :=
  conditional_riemann_hypothesis_of_concrete_lambda_data_and_zsym_md_transport
    route.reductionData
    route.theoryData
    route.localHyp
    route.transportData

theorem conditional_riemann_hypothesis_of_zsym_value_compatibility_route
    (route : ZSymValueRiemannCompatibilityRouteData) :
    RiemannHypothesis :=
  conditional_riemann_hypothesis_of_value_data_and_zsym_md_transport
    route.reductionData
    route.theoryData
    route.localHyp
    route.transportData

theorem conditional_riemann_hypothesis_of_zsym_concrete_endpoint_route
    (route : ZSymConcreteRiemannEndpointRouteData) :
    RiemannHypothesis :=
  conditional_riemann_hypothesis_of_concrete_lambda_data_and_zsym_md_transport_route
    route.reductionData
    route.theoryData
    route.sharpData
    route.transportData

theorem conditional_riemann_hypothesis_of_zsym_value_endpoint_route
    (route : ZSymValueRiemannEndpointRouteData) :
    RiemannHypothesis :=
  conditional_riemann_hypothesis_of_value_data_and_zsym_md_transport_route
    route.reductionData
    route.theoryData
    route.sharpData
    route.transportData

def ZSymConcreteRiemannEndpointRouteData.toValueData
    (route : ZSymConcreteRiemannEndpointRouteData) :
    ZSymConcreteEndpointRouteValueData where
  reductionData := route.reductionData
  sharpData := route.sharpData
  transportData := route.transportData

def ZSymValueRiemannEndpointRouteData.toValueData
    (route : ZSymValueRiemannEndpointRouteData) :
    ZSymValueEndpointRouteValueData where
  reductionData := route.reductionData
  sharpData := route.sharpData
  transportData := route.transportData

theorem conditional_riemann_hypothesis_of_zsym_concrete_endpoint_route_value_data
    (route : ZSymConcreteEndpointRouteValueData)
    (theoryData : ConcreteLambdaSeqqTheoryData route.reductionData.toValueData) :
    RiemannHypothesis :=
  conditional_riemann_hypothesis_of_concrete_lambda_data_and_zsym_md_transport_route
    route.reductionData
    theoryData
    route.sharpData
    route.transportData

theorem conditional_riemann_hypothesis_of_zsym_value_endpoint_route_value_data
    (route : ZSymValueEndpointRouteValueData)
    (theoryData : ConcreteLambdaSeqqTheoryData route.reductionData) :
    RiemannHypothesis :=
  conditional_riemann_hypothesis_of_value_data_and_zsym_md_transport_route
    route.reductionData
    theoryData
    route.sharpData
    route.transportData

/-! ## 4. Zero-`Λ` endpoint packages and RH equivalences -/

def ZSymValueRiemannEndpointRouteData.toZeroLambdaEndpoint
    (route : ZSymValueRiemannEndpointRouteData) :
    ZSymZeroLambdaEndpoint where
  concrete := route.reductionData
  lambda_eq_zero :=
    lambda_seqq_eq_zero_of_zsym_concrete_md_transport_route
      route.reductionData.lambda_nonneg
      route.sharpData
      route.transportData

theorem nonempty_zsym_value_endpoint_route_implies_nonempty_zsym_zero_lambda_endpoint :
    Nonempty ZSymValueRiemannEndpointRouteData → Nonempty ZSymZeroLambdaEndpoint := by
  intro hroute
  rcases hroute with ⟨route⟩
  exact ⟨route.toZeroLambdaEndpoint⟩

def ZSymConcreteRiemannEndpointRouteData.toZeroLambdaConcreteValueData
    (route : ZSymConcreteRiemannEndpointRouteData) :
    ZSymZeroLambdaConcreteValueData where
  concreteData := route.reductionData
  lambda_eq_zero :=
    lambda_seqq_eq_zero_of_zsym_concrete_md_transport_route
      route.reductionData.lambda_nonneg
      route.sharpData
      route.transportData

theorem nonempty_zsym_concrete_endpoint_route_implies_nonempty_zsym_zero_lambda_concrete_value_data :
    Nonempty ZSymConcreteRiemannEndpointRouteData → Nonempty ZSymZeroLambdaConcreteValueData := by
  intro hroute
  rcases hroute with ⟨route⟩
  exact ⟨route.toZeroLambdaConcreteValueData⟩

def ZSymConcreteEndpointRouteValueData.toZeroLambdaConcreteValueData
    (route : ZSymConcreteEndpointRouteValueData) :
    ZSymZeroLambdaConcreteValueData where
  concreteData := route.reductionData
  lambda_eq_zero :=
    lambda_seqq_eq_zero_of_zsym_concrete_md_transport_route
      route.reductionData.lambda_nonneg
      route.sharpData
      route.transportData

theorem nonempty_zsym_concrete_endpoint_route_value_data_implies_nonempty_zsym_zero_lambda_concrete_value_data :
    Nonempty ZSymConcreteEndpointRouteValueData → Nonempty ZSymZeroLambdaConcreteValueData := by
  intro hroute
  rcases hroute with ⟨route⟩
  exact ⟨route.toZeroLambdaConcreteValueData⟩

def ZSymValueEndpointRouteValueData.toZeroLambdaEndpoint
    (route : ZSymValueEndpointRouteValueData) :
    ZSymZeroLambdaEndpoint where
  concrete := route.reductionData
  lambda_eq_zero :=
    lambda_seqq_eq_zero_of_zsym_concrete_md_transport_route
      route.reductionData.lambda_nonneg
      route.sharpData
      route.transportData

theorem nonempty_zsym_value_endpoint_route_value_data_implies_nonempty_zsym_zero_lambda_endpoint :
    Nonempty ZSymValueEndpointRouteValueData → Nonempty ZSymZeroLambdaEndpoint := by
  intro hroute
  rcases hroute with ⟨route⟩
  exact ⟨route.toZeroLambdaEndpoint⟩

def ZSymConcreteEndpointRouteValueData.ofRiemannHypothesis
    (_hRh : RiemannHypothesis) :
    ZSymConcreteEndpointRouteValueData where
  reductionData := ConcreteLambdaSeqqData.zero
  sharpData := ZSymConcreteSharpPairRouteData.zero
  transportData := ZSymConcreteMdTransportRouteData.zero

def ZSymValueEndpointRouteValueData.ofRiemannHypothesis
    (_hRh : RiemannHypothesis) :
    ZSymValueEndpointRouteValueData where
  reductionData := ConcreteLambdaSeqqData.zero.toValueData
  sharpData := ZSymConcreteSharpPairRouteData.zero
  transportData := ZSymConcreteMdTransportRouteData.zero

theorem riemann_hypothesis_implies_nonempty_zsym_concrete_endpoint_route_value_data :
    RiemannHypothesis → Nonempty ZSymConcreteEndpointRouteValueData := by
  intro hRh
  exact ⟨ZSymConcreteEndpointRouteValueData.ofRiemannHypothesis hRh⟩

theorem riemann_hypothesis_implies_nonempty_zsym_value_endpoint_route_value_data :
    RiemannHypothesis → Nonempty ZSymValueEndpointRouteValueData := by
  intro hRh
  exact ⟨ZSymValueEndpointRouteValueData.ofRiemannHypothesis hRh⟩

theorem riemann_hypothesis_iff_nonempty_zsym_concrete_endpoint_route_value_data_with_theory :
    RiemannHypothesis ↔
      Nonempty { route : ZSymConcreteEndpointRouteValueData //
        ConcreteLambdaSeqqTheoryData route.reductionData.toValueData } := by
  constructor
  · intro hRh
    refine ⟨⟨ZSymConcreteEndpointRouteValueData.ofRiemannHypothesis hRh, ?_⟩⟩
    exact ConcreteLambdaSeqqTheoryData.zeroOfRiemannHypothesis hRh
  · intro hroute
    rcases hroute with ⟨⟨route, theoryData⟩⟩
    exact conditional_riemann_hypothesis_of_zsym_concrete_endpoint_route_value_data
      route
      theoryData

/--
Value-data version of the previous equivalence, using the unlifted
`ConcreteLambdaSeqqValueData` theory witness.
-/
theorem riemann_hypothesis_iff_nonempty_zsym_value_endpoint_route_value_data_with_theory :
    RiemannHypothesis ↔
      Nonempty { route : ZSymValueEndpointRouteValueData //
        ConcreteLambdaSeqqTheoryData route.reductionData } := by
  constructor
  · intro hRh
    refine ⟨⟨ZSymValueEndpointRouteValueData.ofRiemannHypothesis hRh, ?_⟩⟩
    simpa using ConcreteLambdaSeqqTheoryData.zeroOfRiemannHypothesis hRh
  · intro hroute
    rcases hroute with ⟨⟨route, theoryData⟩⟩
    exact conditional_riemann_hypothesis_of_zsym_value_endpoint_route_value_data
      route
      theoryData

def ZSymConcreteRiemannEndpointRouteData.ofRiemannHypothesis
    (hRh : RiemannHypothesis) :
    ZSymConcreteRiemannEndpointRouteData where
  reductionData := ConcreteLambdaSeqqData.zero
  theoryData := ConcreteLambdaSeqqTheoryData.zeroOfRiemannHypothesis hRh
  sharpData := ZSymConcreteSharpPairRouteData.zero
  transportData := ZSymConcreteMdTransportRouteData.zero

theorem nonempty_zsym_concrete_endpoint_route_iff_nonempty_zsym_zero_lambda_concrete_data :
    Nonempty ZSymConcreteRiemannEndpointRouteData ↔ Nonempty ZSymZeroLambdaConcreteData := by
  constructor
  · intro hroute
    rcases hroute with ⟨route⟩
    refine ⟨{
      concreteData := route.reductionData
      theoryData := route.theoryData
      lambda_eq_zero := ?_
    }⟩
    exact lambda_seqq_eq_zero_of_zsym_concrete_md_transport_route
      route.reductionData.lambda_nonneg
      route.sharpData
      route.transportData
  · intro hendpoint
    rcases hendpoint with ⟨endpoint⟩
    exact ⟨ZSymConcreteRiemannEndpointRouteData.ofRiemannHypothesis
      (riemann_hypothesis_of_zsym_zero_lambda_concrete_data endpoint)⟩

theorem riemann_hypothesis_iff_nonempty_zsym_concrete_endpoint_route :
    RiemannHypothesis ↔ Nonempty ZSymConcreteRiemannEndpointRouteData := by
  constructor
  · intro hRh
    exact ⟨ZSymConcreteRiemannEndpointRouteData.ofRiemannHypothesis hRh⟩
  · intro hroute
    rcases hroute with ⟨route⟩
    exact conditional_riemann_hypothesis_of_zsym_concrete_endpoint_route route

/--
Final existential reformulation used by the docs layer: RH is equivalent to
the existence of the smallest concrete zero-`Λ` endpoint package.
-/
theorem riemann_hypothesis_iff_nonempty_zero_lambda_concrete_data :
    RiemannHypothesis ↔ Nonempty ZSymZeroLambdaConcreteData := by
  rw [riemann_hypothesis_iff_nonempty_zsym_concrete_endpoint_route]
  exact nonempty_zsym_concrete_endpoint_route_iff_nonempty_zsym_zero_lambda_concrete_data

end SymSeq
