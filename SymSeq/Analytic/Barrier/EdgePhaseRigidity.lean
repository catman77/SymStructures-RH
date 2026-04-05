import SymSeq.Analytic.FourierEdge.Transport

/-!
# Edge-Phase Rigidity Exclusions

This file isolates the exclusion hypotheses used by the barrier argument,
especially the no-pinched-lattice/no-boundary-spike conditions. It is the
negative side of the edge-rigidity mechanism.
-/

namespace SymSeq

/-! ## 1. Exclusion packages for the barrier mechanism -/

def PinchedExclusion
    (seq : SharpCriticalSequence) (_profile : ArithmeticSideProfile seq) : Prop :=
  TailRigidityPrinciple seq → False

abbrev BoundarySpikeExclusion := PinchedExclusion

abbrev PinchedLatticeExclusion := PinchedExclusion

structure EdgeBarrierExclusionHypotheses where
  no_pinched_lattice_hyp :
    ∀ (seq : SharpCriticalSequence) (_profile : ArithmeticSideProfile seq),
      PinchedLatticeExclusion seq _profile

structure EdgeBarrierExclusionData where
  no_pinched_lattice :
    ∀ (seq : SharpCriticalSequence) (_profile : ArithmeticSideProfile seq),
      PinchedLatticeExclusion seq _profile

structure EdgeBarrierPinchedExclusionData where
  no_pinched_lattice :
    ∀ (seq : SharpCriticalSequence) (_profile : ArithmeticSideProfile seq),
      PinchedLatticeExclusion seq _profile

/--
Build pinched-exclusion data from the background-rigidity assumption surface.

This repackages the already-proved background-rigidity contradiction as the
negative input consumed by the barrier assembly layer.
-/
def EdgeBarrierPinchedExclusionData.ofBackgroundRigidityData
    (data : FourierEdgeBackgroundRigidityAssumptions) :
    EdgeBarrierPinchedExclusionData where
  no_pinched_lattice := background_rigidity_law data

def EdgeBarrierPinchedExclusionData.ofBackgroundRigidityWitnessData
    (data : FourierEdgeBackgroundRigidityWitnessAssumptions) :
    EdgeBarrierPinchedExclusionData :=
  EdgeBarrierPinchedExclusionData.ofBackgroundRigidityData
    (FourierEdgeBackgroundRigidityAssumptions.ofWitnessAssumptions data)

def EdgeBarrierPinchedExclusionData.ofBackgroundRigidityProgramData
    (data : FourierEdgeBackgroundRigidityProgramData) :
    EdgeBarrierPinchedExclusionData where
  no_pinched_lattice := background_rigidity_law_of_program_data data

def EdgeBarrierPinchedExclusionData.ofExclusionHypotheses
    (data : EdgeBarrierExclusionHypotheses) :
    EdgeBarrierPinchedExclusionData where
  no_pinched_lattice := data.no_pinched_lattice_hyp

def EdgeBarrierPinchedExclusionData.ofExclusionData
    (data : EdgeBarrierExclusionData) :
    EdgeBarrierPinchedExclusionData where
  no_pinched_lattice := data.no_pinched_lattice

theorem no_boundary_spike_of_pinched_exclusion_data
    (data : EdgeBarrierPinchedExclusionData)
    (seq : SharpCriticalSequence)
    (_profile : ArithmeticSideProfile seq)
    : BoundarySpikeExclusion seq _profile :=
  data.no_pinched_lattice seq _profile

theorem no_boundary_spike_of_exclusion_hypotheses
    (data : EdgeBarrierExclusionHypotheses)
    (seq : SharpCriticalSequence)
    (_profile : ArithmeticSideProfile seq)
    : BoundarySpikeExclusion seq _profile :=
  data.no_pinched_lattice_hyp seq _profile

theorem no_boundary_spike_of_exclusion_data
    (data : EdgeBarrierExclusionData)
    (seq : SharpCriticalSequence)
    (_profile : ArithmeticSideProfile seq)
    : BoundarySpikeExclusion seq _profile :=
  data.no_pinched_lattice seq _profile

def EdgeBarrierExclusionHypotheses.ofData
    (data : EdgeBarrierExclusionData) :
    EdgeBarrierExclusionHypotheses where
  no_pinched_lattice_hyp := data.no_pinched_lattice

def EdgeBarrierExclusionHypotheses.ofPinchedData
    (data : EdgeBarrierPinchedExclusionData) :
    EdgeBarrierExclusionHypotheses where
  no_pinched_lattice_hyp := data.no_pinched_lattice

def EdgeBarrierExclusionHypotheses.ofBackgroundRigidityData
    (data : FourierEdgeBackgroundRigidityAssumptions) :
    EdgeBarrierExclusionHypotheses :=
  EdgeBarrierExclusionHypotheses.ofPinchedData
    (EdgeBarrierPinchedExclusionData.ofBackgroundRigidityData data)

def EdgeBarrierExclusionHypotheses.ofBackgroundRigidityWitnessData
    (data : FourierEdgeBackgroundRigidityWitnessAssumptions) :
    EdgeBarrierExclusionHypotheses :=
  EdgeBarrierExclusionHypotheses.ofPinchedData
    (EdgeBarrierPinchedExclusionData.ofBackgroundRigidityWitnessData data)

def EdgeBarrierExclusionHypotheses.ofBackgroundRigidityProgramData
    (data : FourierEdgeBackgroundRigidityProgramData) :
    EdgeBarrierExclusionHypotheses :=
  EdgeBarrierExclusionHypotheses.ofPinchedData
    (EdgeBarrierPinchedExclusionData.ofBackgroundRigidityProgramData data)

/-! ## 2. Full rigidity packages and contexts -/

structure EdgePhaseRigidityHypotheses (Λ : ℝ) extends C6C7SharpPairHypotheses Λ where
  modulated_measure_of_profile_hyp :
    ∀ seq : SharpCriticalSequence, ArithmeticSideProfile seq → ModulatedMeasure
  pair_extraction_data_hyp :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq),
      PairExtractionData (modulated_measure_of_profile_hyp seq profile)
  edge_cutoff_data_hyp :
    ∀ seq : SharpCriticalSequence, ArithmeticSideProfile seq → EdgeCutoffData
  positive_transport_background_control_hyp_explicit :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq) (ξ : ℝ),
      0 <= modulated_measure_total ((pair_extraction_data_hyp seq profile).backgroundPart) ξ
  reciprocal_edge_kernel_identity_hyp_explicit :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq),
      let edge := edge_cutoff_data_hyp seq profile
      reciprocal_edge_kernel edge = edge.leftDistance + edge.rightDistance
  pinched_exclusion_data_hyp : EdgeBarrierPinchedExclusionData

structure EdgePhaseRigidityContext extends SharpPairReductionContext where
  modulated_measure_of_profile :
    ∀ seq : SharpCriticalSequence, ArithmeticSideProfile seq → ModulatedMeasure
  pair_extraction_data :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq),
      PairExtractionData (modulated_measure_of_profile seq profile)
  edge_cutoff_data :
    ∀ seq : SharpCriticalSequence, ArithmeticSideProfile seq → EdgeCutoffData
  positive_transport_background_control_hyp :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq) (ξ : ℝ),
      0 <= modulated_measure_total ((pair_extraction_data seq profile).backgroundPart) ξ
  reciprocal_edge_kernel_identity_hyp :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq),
      let edge := edge_cutoff_data seq profile
      reciprocal_edge_kernel edge = edge.leftDistance + edge.rightDistance
  pinched_exclusion_data : EdgeBarrierPinchedExclusionData

def EdgePhaseRigidityContext.ofExplicitPackage
    (ctx : RHReductionContext)
    (hyp : EdgePhaseRigidityHypotheses ctx.lambda_seqq) :
    EdgePhaseRigidityContext where
  toSharpPairReductionContext := {
    toRHReductionContext := ctx
    sharp_from_lambda_positive := hyp.c6_sharp_from_lambda_positive
    midpoint_data := hyp.midpoint_data_of_pair
    midpoint_asymptotics := hyp.midpoint_decay_of_pair
    tail_rigidity_from_obstruction := hyp.c7_tail_rigidity_from_obstruction
  }
  modulated_measure_of_profile := hyp.modulated_measure_of_profile_hyp
  pair_extraction_data := hyp.pair_extraction_data_hyp
  edge_cutoff_data := hyp.edge_cutoff_data_hyp
  positive_transport_background_control_hyp := hyp.positive_transport_background_control_hyp_explicit
  reciprocal_edge_kernel_identity_hyp := hyp.reciprocal_edge_kernel_identity_hyp_explicit
  pinched_exclusion_data := hyp.pinched_exclusion_data_hyp

/--
The explicit rigidity package already excludes any sharp Lehmer sequence.

This is the contradiction theorem exported before the RH-facing wrappers are
applied: pinched exclusion plus tail rigidity is enough to force `False`.
-/
theorem no_strong_sharp_lehmer_sequence_of_explicit_package
    (ctx : RHReductionContext)
    (hyp : EdgePhaseRigidityHypotheses ctx.lambda_seqq)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (htail : TailRigidityPrinciple seq) : False :=
  hyp.pinched_exclusion_data_hyp.no_pinched_lattice seq profile htail

theorem positive_transport_background_control (ctx : EdgePhaseRigidityContext)
    (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq) (ξ : ℝ) :
    0 <= modulated_measure_total ((ctx.pair_extraction_data seq profile).backgroundPart) ξ :=
  ctx.positive_transport_background_control_hyp seq profile ξ

theorem reciprocal_edge_kernel_identity (ctx : EdgePhaseRigidityContext)
    (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq) :
    let edge := ctx.edge_cutoff_data seq profile
    reciprocal_edge_kernel edge = edge.leftDistance + edge.rightDistance :=
  ctx.reciprocal_edge_kernel_identity_hyp seq profile

end SymSeq
