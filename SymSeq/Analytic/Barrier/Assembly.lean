import SymSeq.Analytic.Barrier.EdgePhaseRigidity

/-!
# Barrier Assembly

This file assembles the edge-phase-rigidity hypotheses from transport and
exclusion inputs. In the article story, it is the bundling step where separate
analytic ingredients become one reusable rigidity package.
-/

namespace SymSeq

/-! ## 1. Bundling transport and exclusion into rigidity hypotheses -/

/--
Build the full edge-phase-rigidity hypothesis package from independent
transport and exclusion inputs.

This is the main assembly constructor in the abstract barrier route: it merges
local sharp-pair data, transport-side background positivity, and pinched-lattice
exclusion into one object consumable by the RH-facing wrappers.
-/
def EdgePhaseRigidityHypotheses.ofTransportAndExclusion
    {Λ : ℝ}
    (localHyp : C6C7SharpPairHypotheses Λ)
    (transport : FourierEdgeTransportHypotheses)
    (exclusion : EdgeBarrierExclusionHypotheses) :
    EdgePhaseRigidityHypotheses Λ where
  toC6C7SharpPairHypotheses := localHyp
  modulated_measure_of_profile_hyp := transport.modulated_measure_of_profile_hyp
  pair_extraction_data_hyp := transport.pair_extraction_data_hyp
  edge_cutoff_data_hyp := transport.edge_cutoff_data_hyp
  positive_transport_background_control_hyp_explicit :=
    transport.positive_transport_background_control_hyp
  reciprocal_edge_kernel_identity_hyp_explicit := transport.reciprocal_edge_kernel_identity_hyp
  pinched_exclusion_data_hyp :=
    EdgeBarrierPinchedExclusionData.ofExclusionHypotheses exclusion

def EdgePhaseRigidityHypotheses.ofBackgroundRigidityData
    {Λ : ℝ}
    (localHyp : C6C7SharpPairHypotheses Λ)
  (transportData : FourierEdgeBackgroundRigidityAssumptions) :
    EdgePhaseRigidityHypotheses Λ where
  toC6C7SharpPairHypotheses := localHyp
  modulated_measure_of_profile_hyp := transportData.modulated_measure_of_profile
  pair_extraction_data_hyp := transportData.pair_extraction_data
  edge_cutoff_data_hyp := transportData.edge_cutoff_data
  positive_transport_background_control_hyp_explicit :=
    positive_transport_background_control_of_structured_data
      transportData.toFourierEdgeStructuredTransportData
  reciprocal_edge_kernel_identity_hyp_explicit :=
    reciprocal_edge_kernel_identity_of_transport_data
      transportData.toFourierEdgeStructuredTransportData.toFourierEdgeTransportData
  pinched_exclusion_data_hyp :=
    EdgeBarrierPinchedExclusionData.ofBackgroundRigidityData transportData

/--
Specialized assembly constructor from the background-rigidity assumption shell.

This is the version used once the md transport layer has already been collapsed
to the abstract background-rigidity interface.
-/
def EdgePhaseRigidityHypotheses.ofBackgroundRigidityWitnessData
    {Λ : ℝ}
    (localHyp : C6C7SharpPairHypotheses Λ)
    (transportData : FourierEdgeBackgroundRigidityWitnessAssumptions) :
    EdgePhaseRigidityHypotheses Λ :=
  EdgePhaseRigidityHypotheses.ofBackgroundRigidityData localHyp
    (FourierEdgeBackgroundRigidityAssumptions.ofWitnessAssumptions transportData)

def EdgePhaseRigidityHypotheses.ofBackgroundRigidityProgramData
    {Λ : ℝ}
    (localHyp : C6C7SharpPairHypotheses Λ)
    (transportData : FourierEdgeBackgroundRigidityProgramData) :
    EdgePhaseRigidityHypotheses Λ where
  toC6C7SharpPairHypotheses := localHyp
  modulated_measure_of_profile_hyp := transportData.modulated_measure_of_profile
  pair_extraction_data_hyp := transportData.pair_extraction_data
  edge_cutoff_data_hyp := transportData.edge_cutoff_data
  positive_transport_background_control_hyp_explicit :=
    positive_transport_background_control_of_structured_data
      transportData.toFourierEdgeStructuredTransportData
  reciprocal_edge_kernel_identity_hyp_explicit :=
    reciprocal_edge_kernel_identity_of_transport_data
      transportData.toFourierEdgeStructuredTransportData.toFourierEdgeTransportData
  pinched_exclusion_data_hyp :=
    EdgeBarrierPinchedExclusionData.ofBackgroundRigidityProgramData transportData

/-! ## 2. Packaging assembled hypotheses into full contexts -/

def EdgePhaseRigidityContext.ofTransportAndExclusion
    (ctx : RHReductionContext)
  (localHyp : C6C7SharpPairHypotheses ctx.lambda_seqq)
    (transport : FourierEdgeTransportHypotheses)
    (exclusion : EdgeBarrierExclusionHypotheses) :
    EdgePhaseRigidityContext :=
  EdgePhaseRigidityContext.ofExplicitPackage ctx
    (EdgePhaseRigidityHypotheses.ofTransportAndExclusion localHyp transport exclusion)

def EdgePhaseRigidityContext.ofTransportDataAndExclusion
    (ctx : RHReductionContext)
  (localHyp : C6C7SharpPairHypotheses ctx.lambda_seqq)
    (transportData : FourierEdgeTransportData)
    (exclusion : EdgeBarrierExclusionHypotheses) :
    EdgePhaseRigidityContext :=
  EdgePhaseRigidityContext.ofTransportAndExclusion ctx localHyp
    (FourierEdgeTransportHypotheses.ofData transportData) exclusion

def EdgePhaseRigidityContext.ofTransportDataAndExclusionData
    (ctx : RHReductionContext)
  (localHyp : C6C7SharpPairHypotheses ctx.lambda_seqq)
    (transportData : FourierEdgeTransportData)
    (exclusionData : EdgeBarrierExclusionData) :
    EdgePhaseRigidityContext :=
  EdgePhaseRigidityContext.ofTransportDataAndExclusion ctx localHyp
    transportData (EdgeBarrierExclusionHypotheses.ofData exclusionData)

def EdgePhaseRigidityContext.ofStructuredTransportDataAndExclusion
    (ctx : RHReductionContext)
  (localHyp : C6C7SharpPairHypotheses ctx.lambda_seqq)
    (transportData : FourierEdgeStructuredTransportData)
    (exclusion : EdgeBarrierExclusionHypotheses) :
    EdgePhaseRigidityContext :=
  EdgePhaseRigidityContext.ofTransportAndExclusion ctx localHyp
    (FourierEdgeTransportHypotheses.ofStructuredData transportData) exclusion

def EdgePhaseRigidityContext.ofStructuredTransportDataAndExclusionData
    (ctx : RHReductionContext)
  (localHyp : C6C7SharpPairHypotheses ctx.lambda_seqq)
    (transportData : FourierEdgeStructuredTransportData)
    (exclusionData : EdgeBarrierExclusionData) :
    EdgePhaseRigidityContext :=
  EdgePhaseRigidityContext.ofStructuredTransportDataAndExclusion ctx localHyp
    transportData (EdgeBarrierExclusionHypotheses.ofData exclusionData)

def EdgePhaseRigidityContext.ofTransportDataAndPinchedExclusionData
    (ctx : RHReductionContext)
  (localHyp : C6C7SharpPairHypotheses ctx.lambda_seqq)
    (transportData : FourierEdgeTransportData)
    (exclusionData : EdgeBarrierPinchedExclusionData) :
    EdgePhaseRigidityContext :=
  EdgePhaseRigidityContext.ofTransportDataAndExclusion ctx localHyp
    transportData (EdgeBarrierExclusionHypotheses.ofPinchedData exclusionData)

def EdgePhaseRigidityContext.ofStructuredTransportDataAndPinchedExclusionData
    (ctx : RHReductionContext)
  (localHyp : C6C7SharpPairHypotheses ctx.lambda_seqq)
    (transportData : FourierEdgeStructuredTransportData)
    (exclusionData : EdgeBarrierPinchedExclusionData) :
    EdgePhaseRigidityContext :=
  EdgePhaseRigidityContext.ofStructuredTransportDataAndExclusion ctx localHyp
    transportData (EdgeBarrierExclusionHypotheses.ofPinchedData exclusionData)

def EdgePhaseRigidityContext.ofBackgroundRigidityWitnessDataAndExclusion
    (ctx : RHReductionContext)
  (localHyp : C6C7SharpPairHypotheses ctx.lambda_seqq)
    (transportData : FourierEdgeBackgroundRigidityWitnessAssumptions)
    (exclusion : EdgeBarrierExclusionHypotheses) :
    EdgePhaseRigidityContext :=
  EdgePhaseRigidityContext.ofTransportAndExclusion ctx localHyp
    (FourierEdgeTransportHypotheses.ofBackgroundRigidityWitnessAssumptions transportData) exclusion

def EdgePhaseRigidityContext.ofBackgroundRigidityWitnessDataAndExclusionData
    (ctx : RHReductionContext)
  (localHyp : C6C7SharpPairHypotheses ctx.lambda_seqq)
    (transportData : FourierEdgeBackgroundRigidityWitnessAssumptions)
    (exclusionData : EdgeBarrierExclusionData) :
    EdgePhaseRigidityContext :=
  EdgePhaseRigidityContext.ofBackgroundRigidityWitnessDataAndExclusion ctx localHyp
    transportData (EdgeBarrierExclusionHypotheses.ofData exclusionData)

def EdgePhaseRigidityContext.ofBackgroundRigidityWitnessDataAndPinchedExclusionData
    (ctx : RHReductionContext)
  (localHyp : C6C7SharpPairHypotheses ctx.lambda_seqq)
    (transportData : FourierEdgeBackgroundRigidityWitnessAssumptions)
    (exclusionData : EdgeBarrierPinchedExclusionData) :
    EdgePhaseRigidityContext :=
  EdgePhaseRigidityContext.ofBackgroundRigidityWitnessDataAndExclusion ctx localHyp
    transportData (EdgeBarrierExclusionHypotheses.ofPinchedData exclusionData)

def EdgePhaseRigidityContext.ofBackgroundRigidityData
    (ctx : RHReductionContext)
  (localHyp : C6C7SharpPairHypotheses ctx.lambda_seqq)
    (transportData : FourierEdgeBackgroundRigidityAssumptions) :
    EdgePhaseRigidityContext :=
  EdgePhaseRigidityContext.ofExplicitPackage ctx
    (EdgePhaseRigidityHypotheses.ofBackgroundRigidityData localHyp transportData)

def EdgePhaseRigidityContext.ofBackgroundRigidityWitnessData
    (ctx : RHReductionContext)
  (localHyp : C6C7SharpPairHypotheses ctx.lambda_seqq)
    (transportData : FourierEdgeBackgroundRigidityWitnessAssumptions) :
    EdgePhaseRigidityContext :=
  EdgePhaseRigidityContext.ofExplicitPackage ctx
    (EdgePhaseRigidityHypotheses.ofBackgroundRigidityWitnessData localHyp transportData)

def EdgePhaseRigidityContext.ofBackgroundRigidityProgramData
    (ctx : RHReductionContext)
    (localHyp : C6C7SharpPairHypotheses ctx.lambda_seqq)
    (transportData : FourierEdgeBackgroundRigidityProgramData) :
    EdgePhaseRigidityContext :=
  EdgePhaseRigidityContext.ofExplicitPackage ctx
    (EdgePhaseRigidityHypotheses.ofBackgroundRigidityProgramData localHyp transportData)

end SymSeq
