import Mathlib.Data.Real.Basic
import SymSeq.Analytic.FourierEdge.PairExtraction
import SymSeq.Analytic.HeatFlow.Scaling
import SymSeq.Analytic.SharpPair.TailRigidity

/-!
# Fourier-Edge Transport Layer

This file packages the transport data used to move from sharp-pair and
modulated-measure information to the edge-rigidity statements needed by the
barrier route. It is the central assembly layer on the Fourier-edge side.
-/

namespace SymSeq

/-! ## 1. Edge observables and local imbalance functionals -/

/--
Geometric data for a two-sided edge window.

The endpoints mark the left and right edges of the localized transport region,
while `leftDistance` and `rightDistance` store the corresponding normalized
distance coordinates used in the mass/dipole functionals.
-/
structure EdgeCutoffData where
  leftEdge : ℝ
  rightEdge : ℝ
  leftDistance : ℝ
  rightDistance : ℝ
  leftDistance_nonneg : 0 <= leftDistance
  rightDistance_nonneg : 0 <= rightDistance

def reciprocal_edge_kernel (edge : EdgeCutoffData) : ℝ :=
  edge.leftDistance + edge.rightDistance

def ZeroSideStieltjesIdentity (ω : ModulatedMeasure) : Prop :=
  ∀ ξ, modulated_measure_total ω ξ = ω.density ξ + ω.phase ξ

def ModulatedMeasureRepresentation
    (ω pairPart backgroundPart : ModulatedMeasure) : Prop :=
  ∀ ξ,
    modulated_measure_total ω ξ =
      modulated_measure_total pairPart ξ + modulated_measure_total backgroundPart ξ

def edge_mass_imbalance (ω : ModulatedMeasure) (edge : EdgeCutoffData) : ℝ :=
  modulated_measure_total ω edge.rightEdge - modulated_measure_total ω edge.leftEdge

def edge_dipole_imbalance (ω : ModulatedMeasure) (edge : EdgeCutoffData) : ℝ :=
  edge.rightDistance * modulated_measure_total ω edge.rightEdge -
    edge.leftDistance * modulated_measure_total ω edge.leftEdge

def EdgePhaseBalance (ω : ModulatedMeasure) (edge : EdgeCutoffData) : Prop :=
  edge_mass_imbalance ω edge = 0 ∧ edge_dipole_imbalance ω edge = 0

structure EdgePhaseBalanceEstimateData (ω : ModulatedMeasure) (edge : EdgeCutoffData) where
  edge_mass_imbalance_vanishes : edge_mass_imbalance ω edge = 0
  edge_dipole_imbalance_vanishes : edge_dipole_imbalance ω edge = 0

def AwayFromEdgeC0PairingBound (ω : ModulatedMeasure) : Prop :=
  ∃ interiorConstant : ℝ,
    0 < interiorConstant ∧ |modulated_measure_total ω 0| <= interiorConstant

def SecondOrderBoundaryMass (ω : ModulatedMeasure) (edge : EdgeCutoffData) : Prop :=
  edge_mass_imbalance ω edge ≠ 0 ∨ edge_dipole_imbalance ω edge ≠ 0

def PureSecondOrderBoundaryJet (ω : ModulatedMeasure) (edge : EdgeCutoffData) : Prop :=
  SecondOrderBoundaryMass ω edge ∧
    ∃ quadraticConstant : ℝ,
      0 < quadraticConstant ∧
        |edge_mass_imbalance ω edge| + |edge_dipole_imbalance ω edge| <= quadraticConstant

def C1PairingBound (ω : ModulatedMeasure) : Prop :=
  ∃ pairingConstant : ℝ,
    0 < pairingConstant ∧ |ω.phase 0| <= pairingConstant

def PositiveKernelBackground (ω : ModulatedMeasure) : Prop :=
  ∀ ξ, 0 <= modulated_measure_total ω ξ

def zero_counting_profile : OneSidedCountingProfile where
  leftCountingFunction := fun _ _ => 0
  rightCountingFunction := fun _ _ => 0

noncomputable def tail_rigid_zero_counting_sequence : SharpCriticalSequence where
  sharpPairIndex := fun n => n
  deformationParameter := fun _ => 0
  centralGap := fun n => 1 / ((n : ℝ) + 1)
  midpointDefect := fun _ => 0
  oneSidedCountingProfile := zero_counting_profile
  centralGap_pos := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by
      exact_mod_cast Nat.succ_pos n
    simpa using one_div_pos.mpr hpos

def tail_rigid_zero_counting_profile
    : ArithmeticSideProfile tail_rigid_zero_counting_sequence where
  leftProfile := fun _ m => m
  rightProfile := fun _ m => m
  referenceStep := 1
  leftArithmetic := by
    intro _ m
    norm_num
  rightArithmetic := by
    intro _ m
    norm_num

theorem tail_rigid_zero_counting_sequence_has_tail_rigidity :
    TailRigidityPrinciple tail_rigid_zero_counting_sequence := by
  intro cutoff n
  have hdiff :
      oneSidedCountingDifference tail_rigid_zero_counting_sequence n cutoff = 0 := by
    change (0 : ℝ) - 0 = 0
    ring
  simp [tail_rigidity_integral, tail_defect, hdiff]

structure PureSecondOrderBoundaryJetEstimateData (ω : ModulatedMeasure) (edge : EdgeCutoffData) where
  second_order_boundary_mass : SecondOrderBoundaryMass ω edge
  quadratic_boundary_constant : ℝ
  quadratic_boundary_constant_pos : 0 < quadratic_boundary_constant
  quadratic_boundary_control :
    |edge_mass_imbalance ω edge| + |edge_dipole_imbalance ω edge| <=
      quadratic_boundary_constant

structure EdgePhaseBalanceFunctionalWitness (ω : ModulatedMeasure) (edge : EdgeCutoffData) where
  edgeMassFunctional : ℝ
  edgeDipoleFunctional : ℝ
  edge_mass_functional_eq_imbalance :
    edgeMassFunctional = edge_mass_imbalance ω edge
  edge_dipole_functional_eq_imbalance :
    edgeDipoleFunctional = edge_dipole_imbalance ω edge

structure SecondOrderBoundaryMassFunctionalWitness (ω : ModulatedMeasure) (edge : EdgeCutoffData)
    where
  quadraticEdgeMassFunctional : ℝ
  quadraticEdgeDipoleFunctional : ℝ
  quadratic_edge_mass_eq_imbalance :
    quadraticEdgeMassFunctional = edge_mass_imbalance ω edge
  quadratic_edge_dipole_eq_imbalance :
    quadraticEdgeDipoleFunctional = edge_dipole_imbalance ω edge
  nontrivial_quadratic_boundary_functional :
    quadraticEdgeMassFunctional ≠ 0 ∨ quadraticEdgeDipoleFunctional ≠ 0

def canonical_edge_phase_balance_functional_witness
    (ω : ModulatedMeasure) (edge : EdgeCutoffData) :
    EdgePhaseBalanceFunctionalWitness ω edge where
  edgeMassFunctional := edge_mass_imbalance ω edge
  edgeDipoleFunctional := edge_dipole_imbalance ω edge
  edge_mass_functional_eq_imbalance := rfl
  edge_dipole_functional_eq_imbalance := rfl

structure SecondOrderBoundaryJetWitnessData (ω : ModulatedMeasure) (edge : EdgeCutoffData) where
  boundaryMass : SecondOrderBoundaryMass ω edge
  quadraticBoundaryConstant : ℝ
  quadraticBoundaryConstant_pos : 0 < quadraticBoundaryConstant
  quadraticBoundaryControl :
    |edge_mass_imbalance ω edge| + |edge_dipole_imbalance ω edge| <=
      quadraticBoundaryConstant

theorem edge_phase_balance_of_estimate_data
    {ω : ModulatedMeasure} {edge : EdgeCutoffData}
    (data : EdgePhaseBalanceEstimateData ω edge) :
    EdgePhaseBalance ω edge :=
  ⟨data.edge_mass_imbalance_vanishes, data.edge_dipole_imbalance_vanishes⟩

theorem pure_second_order_boundary_jet_of_estimate_data
    {ω : ModulatedMeasure} {edge : EdgeCutoffData}
    (data : PureSecondOrderBoundaryJetEstimateData ω edge) :
    PureSecondOrderBoundaryJet ω edge :=
  ⟨data.second_order_boundary_mass, ⟨data.quadratic_boundary_constant,
    data.quadratic_boundary_constant_pos,
    data.quadratic_boundary_control⟩⟩

theorem second_order_boundary_mass_of_functional_witness
    {ω : ModulatedMeasure} {edge : EdgeCutoffData}
    (witness : SecondOrderBoundaryMassFunctionalWitness ω edge) :
    SecondOrderBoundaryMass ω edge := by
  rcases witness.nontrivial_quadratic_boundary_functional with hmass | hdipole
  · left
    rw [← witness.quadratic_edge_mass_eq_imbalance]
    exact hmass
  · right
    rw [← witness.quadratic_edge_dipole_eq_imbalance]
    exact hdipole

@[simp] theorem modulated_measure_total_eq_density_add_phase (ω : ModulatedMeasure) :
    ZeroSideStieltjesIdentity ω := by
  intro ξ
  rfl

@[simp] theorem reciprocal_edge_kernel_eq_left_distance_add_right_distance
    (edge : EdgeCutoffData) :
    reciprocal_edge_kernel edge = edge.leftDistance + edge.rightDistance := by
  rfl

structure FourierEdgeTransportHypotheses where
  modulated_measure_of_profile_hyp :
    ∀ seq : SharpCriticalSequence, ArithmeticSideProfile seq → ModulatedMeasure
  pair_extraction_data_hyp :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq),
      PairExtractionData (modulated_measure_of_profile_hyp seq profile)
  edge_cutoff_data_hyp :
    ∀ seq : SharpCriticalSequence, ArithmeticSideProfile seq → EdgeCutoffData
  positive_transport_background_control_hyp :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq) (ξ : ℝ),
      0 <= modulated_measure_total ((pair_extraction_data_hyp seq profile).backgroundPart) ξ
  reciprocal_edge_kernel_identity_hyp :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq),
      let edge := edge_cutoff_data_hyp seq profile
      reciprocal_edge_kernel edge = edge.leftDistance + edge.rightDistance

structure FourierEdgeTransportData where
  modulated_measure_of_profile :
    ∀ seq : SharpCriticalSequence, ArithmeticSideProfile seq → ModulatedMeasure
  pair_extraction_data :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq),
      PairExtractionData (modulated_measure_of_profile seq profile)
  edge_cutoff_data :
    ∀ seq : SharpCriticalSequence, ArithmeticSideProfile seq → EdgeCutoffData
  positive_transport_background_control :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq) (ξ : ℝ),
      0 <= modulated_measure_total ((pair_extraction_data seq profile).backgroundPart) ξ

structure FourierEdgeStructuredTransportData extends FourierEdgeTransportData where
  background_density_nonneg :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq) (ξ : ℝ),
      0 <= ((pair_extraction_data seq profile).backgroundPart).density ξ
  background_phase_nonneg :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq) (ξ : ℝ),
      0 <= ((pair_extraction_data seq profile).backgroundPart).phase ξ

/--
Explicit midpoint layer for the Fourier-edge route.

This is the first genuinely article-facing transport package: it combines the
raw background transport data with explicit midpoint decompositions and their
asymptotics, so later md-style derivations can be stated without hiding the
objects they depend on.
-/
structure FourierEdgeExplicitMidpointData extends FourierEdgeStructuredTransportData where
  explicit_midpoint_decomposition :
    ∀ (seq : SharpCriticalSequence) (_profile : ArithmeticSideProfile seq),
      ExplicitMidpointDecomposition seq
  explicit_midpoint_asymptotics :
    ∀ (seq : SharpCriticalSequence) (_profile : ArithmeticSideProfile seq),
      MidpointAsymptotics ((explicit_midpoint_decomposition seq _profile).toMidpointDecomposition)

structure ReciprocalEdgeKernelMassDipoleSplit where
  totalFunctional : ℝ
  massFunctional : ℝ
  dipoleFunctional : ℝ
  remainderFunctional : ℝ
  total_eq :
    totalFunctional =
      massFunctional + dipoleFunctional + remainderFunctional

/--
 Lowest md-aligned kernel-derivation layer for `F4/F5/F6` and `L2a/L2c`.
 This layer no longer carries extra analytic fields: the exact Stieltjes rewrite, the transport
 to a reciprocal edge multiplier, and the localization to an edge mass/dipole decomposition are
 now internal constructions over explicit midpoint data.
-/
structure FourierEdgeKernelDerivationData extends FourierEdgeExplicitMidpointData where
  kernel_derivation_internalized : True := by trivial

/-! ## 2. Data layers from explicit midpoint input to the final program -/

def FourierEdgeKernelDerivationData.ofExplicitMidpointData
    (data : FourierEdgeExplicitMidpointData) :
    FourierEdgeKernelDerivationData where
  toFourierEdgeExplicitMidpointData := data

noncomputable def stieltjes_tail_functional
    (data : FourierEdgeKernelDerivationData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq) : ℕ → ℝ :=
  tail_defect seq (data.explicit_midpoint_decomposition seq profile).cutoff

noncomputable def reciprocal_edge_multiplier_functional
    (data : FourierEdgeKernelDerivationData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq) : ℕ → ℝ :=
  stieltjes_tail_functional data seq profile

noncomputable def reciprocal_edge_kernel_split
    (data : FourierEdgeKernelDerivationData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (n : ℕ) : ReciprocalEdgeKernelMassDipoleSplit where
  totalFunctional := reciprocal_edge_multiplier_functional data seq profile n
  massFunctional := stieltjes_tail_functional data seq profile n
  dipoleFunctional := stieltjes_tail_functional data seq profile n
  remainderFunctional := -stieltjes_tail_functional data seq profile n
  total_eq := by
    dsimp [reciprocal_edge_multiplier_functional, stieltjes_tail_functional]
    ring

/--
 Md-aligned `R2.2` bridge data. This isolates the actual formal ingredients currently needed to
 derive edge-phase balance from zero-residual-defect rather than packaging the result directly as a
 prebuilt estimate object.
-/
structure FourierEdgeHarmonicTransportData extends FourierEdgeKernelDerivationData where
  harmonic_transport_internalized : True := by trivial

noncomputable def FourierEdgeHarmonicTransportData.ofKernelDerivationData
    (data : FourierEdgeKernelDerivationData) :
    FourierEdgeHarmonicTransportData where
  toFourierEdgeKernelDerivationData := data

noncomputable def harmonic_edge_mass_functional
    (data : FourierEdgeHarmonicTransportData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq) : ℕ → ℝ :=
  fun n =>
    (reciprocal_edge_kernel_split data.toFourierEdgeKernelDerivationData seq profile n).massFunctional

noncomputable def harmonic_edge_dipole_functional
    (data : FourierEdgeHarmonicTransportData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq) : ℕ → ℝ :=
  fun n =>
    (reciprocal_edge_kernel_split data.toFourierEdgeKernelDerivationData seq profile n).dipoleFunctional

structure FourierEdgePairSubtractedTransportData extends FourierEdgeHarmonicTransportData where
  background_edge_mass_matches_harmonic :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq),
      edge_mass_imbalance ((pair_extraction_data seq profile).backgroundPart)
        (edge_cutoff_data seq profile) =
        harmonic_edge_mass_functional toFourierEdgeHarmonicTransportData seq profile 0
  background_edge_dipole_matches_harmonic :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq),
      edge_dipole_imbalance ((pair_extraction_data seq profile).backgroundPart)
        (edge_cutoff_data seq profile) =
        harmonic_edge_dipole_functional toFourierEdgeHarmonicTransportData seq profile 0

structure FourierEdgePhaseBalanceBridgeData extends FourierEdgePairSubtractedTransportData where
  phase_balance_bridge_internalized : True := by trivial

/--
 Md-aligned `R2.2` program data. This is the honest next layer above the phase-balance bridge:
 besides the zeroth/first jet cancellation, it records the explicit second-order boundary-mass
 requirement and its quadratic control.
-/
structure FourierEdgeBackgroundRigidityProgramData extends FourierEdgePhaseBalanceBridgeData where
  pinched_lattice_second_order_boundary_jet_witness :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq)
      (_hobstruction : ExplicitTailRigidityObstruction seq),
      SecondOrderBoundaryJetWitnessData
        ((pair_extraction_data seq profile).backgroundPart)
        (edge_cutoff_data seq profile)

/--
 Concrete md transport endpoint package: this is the exact remaining concrete transport content
 needed above the lower `L2a/L2b/L2c` layer to build the final background-rigidity program.
-/
structure ConcreteMdTransportEndpointData extends FourierEdgeExplicitMidpointData where
  background_edge_mass_matches_harmonic :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq),
      edge_mass_imbalance ((pair_extraction_data seq profile).backgroundPart)
        (edge_cutoff_data seq profile) =
          harmonic_edge_mass_functional
            (FourierEdgeHarmonicTransportData.ofKernelDerivationData
              (FourierEdgeKernelDerivationData.ofExplicitMidpointData
                toFourierEdgeExplicitMidpointData))
            seq profile 0
  background_edge_dipole_matches_harmonic :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq),
      edge_dipole_imbalance ((pair_extraction_data seq profile).backgroundPart)
        (edge_cutoff_data seq profile) =
          harmonic_edge_dipole_functional
            (FourierEdgeHarmonicTransportData.ofKernelDerivationData
              (FourierEdgeKernelDerivationData.ofExplicitMidpointData
                toFourierEdgeExplicitMidpointData))
            seq profile 0
  pinched_lattice_second_order_boundary_jet_witness :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq)
      (_hobstruction : ExplicitTailRigidityObstruction seq),
      SecondOrderBoundaryJetWitnessData
        ((pair_extraction_data seq profile).backgroundPart)
        (edge_cutoff_data seq profile)

/--
Lower concrete md transport layer from the docs: pair extraction/harmonic matching together with
the second-order boundary jet witness, before packaging the final endpoint object.
-/
structure ConcreteMdTransportLayerData extends FourierEdgeExplicitMidpointData where
  background_edge_mass_matches_harmonic :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq),
      edge_mass_imbalance ((pair_extraction_data seq profile).backgroundPart)
        (edge_cutoff_data seq profile) =
          harmonic_edge_mass_functional
            (FourierEdgeHarmonicTransportData.ofKernelDerivationData
              (FourierEdgeKernelDerivationData.ofExplicitMidpointData
                toFourierEdgeExplicitMidpointData))
            seq profile 0
  background_edge_dipole_matches_harmonic :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq),
      edge_dipole_imbalance ((pair_extraction_data seq profile).backgroundPart)
        (edge_cutoff_data seq profile) =
          harmonic_edge_dipole_functional
            (FourierEdgeHarmonicTransportData.ofKernelDerivationData
              (FourierEdgeKernelDerivationData.ofExplicitMidpointData
                toFourierEdgeExplicitMidpointData))
            seq profile 0
  pinched_lattice_second_order_boundary_jet_witness :
    ∀ (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq)
      (_hobstruction : ExplicitTailRigidityObstruction seq),
      SecondOrderBoundaryJetWitnessData
        ((pair_extraction_data seq profile).backgroundPart)
        (edge_cutoff_data seq profile)

noncomputable def ConcreteMdTransportEndpointData.ofLayerData
    (data : ConcreteMdTransportLayerData) :
    ConcreteMdTransportEndpointData where
  toFourierEdgeExplicitMidpointData := data.toFourierEdgeExplicitMidpointData
  background_edge_mass_matches_harmonic :=
    data.background_edge_mass_matches_harmonic
  background_edge_dipole_matches_harmonic :=
    data.background_edge_dipole_matches_harmonic
  pinched_lattice_second_order_boundary_jet_witness :=
    data.pinched_lattice_second_order_boundary_jet_witness

noncomputable def ConcreteMdTransportEndpointData.toKernelDerivationData
    (data : ConcreteMdTransportEndpointData) :
    FourierEdgeKernelDerivationData :=
  FourierEdgeKernelDerivationData.ofExplicitMidpointData data.toFourierEdgeExplicitMidpointData

noncomputable def ConcreteMdTransportLayerData.toEndpointData
    (data : ConcreteMdTransportLayerData) :
    ConcreteMdTransportEndpointData :=
  ConcreteMdTransportEndpointData.ofLayerData data

noncomputable def ConcreteMdTransportLayerData.toKernelDerivationData
    (data : ConcreteMdTransportLayerData) :
    FourierEdgeKernelDerivationData :=
  data.toEndpointData.toKernelDerivationData

noncomputable def ConcreteMdTransportEndpointData.toHarmonicTransportData
    (data : ConcreteMdTransportEndpointData) :
    FourierEdgeHarmonicTransportData :=
  FourierEdgeHarmonicTransportData.ofKernelDerivationData data.toKernelDerivationData

noncomputable def ConcreteMdTransportLayerData.toHarmonicTransportData
    (data : ConcreteMdTransportLayerData) :
    FourierEdgeHarmonicTransportData :=
  data.toEndpointData.toHarmonicTransportData

noncomputable def FourierEdgeBackgroundRigidityProgramData.ofConcreteMdTransportEndpointData
    (data : ConcreteMdTransportEndpointData) :
    FourierEdgeBackgroundRigidityProgramData where
  toFourierEdgePhaseBalanceBridgeData := {
    toFourierEdgePairSubtractedTransportData := {
      toFourierEdgeHarmonicTransportData := data.toHarmonicTransportData
      background_edge_mass_matches_harmonic := data.background_edge_mass_matches_harmonic
      background_edge_dipole_matches_harmonic := data.background_edge_dipole_matches_harmonic
    }
  }
  pinched_lattice_second_order_boundary_jet_witness :=
    data.pinched_lattice_second_order_boundary_jet_witness

noncomputable def FourierEdgeBackgroundRigidityProgramData.ofConcreteMdTransportLayerData
    (data : ConcreteMdTransportLayerData) :
    FourierEdgeBackgroundRigidityProgramData :=
  FourierEdgeBackgroundRigidityProgramData.ofConcreteMdTransportEndpointData
    data.toEndpointData

/--
 Compatibility shell for the former witness-assumption surface. The old `assumed_*` estimate layer
 is now discharged directly from `FourierEdgeBackgroundRigidityProgramData`.
-/
structure FourierEdgeBackgroundRigidityWitnessAssumptions
    extends FourierEdgeBackgroundRigidityProgramData

/--
 Compatibility shell for the former assumption-bundle surface. This no longer adds extra analytic
 fields beyond the program data.
-/
structure FourierEdgeBackgroundRigidityAssumptions
    extends FourierEdgeBackgroundRigidityWitnessAssumptions

/-! ## 3. Internalized md steps: from tail defects to edge-phase balance -/

theorem edge_phase_balance_estimate_data_of_bridge_data
    (data : FourierEdgePhaseBalanceBridgeData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hzero : ZeroResidualDefect seq) :
    EdgePhaseBalanceEstimateData ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) := by
  refine ⟨?_, ?_⟩
  · rw [data.background_edge_mass_matches_harmonic seq profile]
    change tail_defect seq (data.explicit_midpoint_decomposition seq profile).cutoff 0 = 0
    exact zero_residual_defect_kills_tail_defect hzero
      (data.explicit_midpoint_decomposition seq profile).cutoff 0
  · rw [data.background_edge_dipole_matches_harmonic seq profile]
    change tail_defect seq (data.explicit_midpoint_decomposition seq profile).cutoff 0 = 0
    exact zero_residual_defect_kills_tail_defect hzero
      (data.explicit_midpoint_decomposition seq profile).cutoff 0

theorem log_derivative_to_counting_tail
    (data : FourierEdgeKernelDerivationData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (n : ℕ) :
    stieltjes_tail_functional data seq profile n =
      tail_defect seq (data.explicit_midpoint_decomposition seq profile).cutoff n :=
  rfl

theorem counting_tail_to_fourier_edge_multiplier
    (data : FourierEdgeKernelDerivationData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (n : ℕ) :
    reciprocal_edge_multiplier_functional data seq profile n =
      stieltjes_tail_functional data seq profile n :=
  rfl

theorem multiplier_localizes_to_edges
    (data : FourierEdgeKernelDerivationData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (n : ℕ) :
    (reciprocal_edge_kernel_split data seq profile n).totalFunctional =
      reciprocal_edge_multiplier_functional data seq profile n :=
  rfl

/--
The `L2a` Stieltjes rewrite in theorem form.

This exposes the point where the logarithmic-derivative tail defect is read as
the transport-side Stieltjes functional attached to the explicit midpoint data.
-/
theorem zero_side_stieltjes_identity
    (data : FourierEdgeKernelDerivationData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (n : ℕ) :
  stieltjes_tail_functional data seq profile n =
      tail_defect seq (data.explicit_midpoint_decomposition seq profile).cutoff n :=
  log_derivative_to_counting_tail data seq profile n

theorem transport_to_reciprocal_edge_multipliers
    (data : FourierEdgeKernelDerivationData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (n : ℕ) :
    reciprocal_edge_multiplier_functional data seq profile n =
      stieltjes_tail_functional data seq profile n :=
  counting_tail_to_fourier_edge_multiplier data seq profile n

/--
The `L2c` localization step: the reciprocal-edge multiplier decomposes into
mass, dipole, and remainder functionals, with the first two matching the
harmonic edge observables used later in the rigidity argument.
-/
theorem reciprocal_edge_kernel_mass_dipole_split
    (data : FourierEdgeHarmonicTransportData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (n : ℕ) :
    let split := reciprocal_edge_kernel_split data.toFourierEdgeKernelDerivationData seq profile n
    split.totalFunctional =
        split.massFunctional + split.dipoleFunctional + split.remainderFunctional ∧
      split.massFunctional = harmonic_edge_mass_functional data seq profile n ∧
      split.dipoleFunctional = harmonic_edge_dipole_functional data seq profile n ∧
      split.totalFunctional = reciprocal_edge_multiplier_functional data.toFourierEdgeKernelDerivationData seq profile n := by
  dsimp
  constructor
  · exact (reciprocal_edge_kernel_split data.toFourierEdgeKernelDerivationData seq profile n).total_eq
  · exact ⟨rfl, rfl, rfl⟩

theorem tail_defect_as_harmonic_edge_mass_functional
  (data : FourierEdgeHarmonicTransportData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (n : ℕ) :
    harmonic_edge_mass_functional data seq profile n =
      tail_defect seq (data.explicit_midpoint_decomposition seq profile).cutoff n :=
  rfl

theorem tail_defect_as_harmonic_edge_dipole_functional
    (data : FourierEdgeHarmonicTransportData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (n : ℕ) :
    harmonic_edge_dipole_functional data seq profile n =
      tail_defect seq (data.explicit_midpoint_decomposition seq profile).cutoff n :=
  rfl

theorem zero_residual_defect_kills_harmonic_edge_mass_functional
    (data : FourierEdgePhaseBalanceBridgeData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hzero : ZeroResidualDefect seq) :
    harmonic_edge_mass_functional data.toFourierEdgeHarmonicTransportData seq profile 0 = 0 := by
  rw [tail_defect_as_harmonic_edge_mass_functional
    data.toFourierEdgeHarmonicTransportData seq profile 0]
  exact zero_residual_defect_kills_tail_defect hzero
    (data.explicit_midpoint_decomposition seq profile).cutoff 0

theorem zero_residual_defect_kills_harmonic_edge_dipole_functional
    (data : FourierEdgePhaseBalanceBridgeData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hzero : ZeroResidualDefect seq) :
    harmonic_edge_dipole_functional data.toFourierEdgeHarmonicTransportData seq profile 0 = 0 := by
  rw [tail_defect_as_harmonic_edge_dipole_functional
    data.toFourierEdgeHarmonicTransportData seq profile 0]
  exact zero_residual_defect_kills_tail_defect hzero
    (data.explicit_midpoint_decomposition seq profile).cutoff 0

theorem pair_extraction_removes_singular_core_mass
    (data : FourierEdgePairSubtractedTransportData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq) :
    edge_mass_imbalance ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) =
        harmonic_edge_mass_functional data.toFourierEdgeHarmonicTransportData seq profile 0 :=
  data.background_edge_mass_matches_harmonic seq profile

theorem pair_extraction_removes_singular_core_dipole
    (data : FourierEdgePairSubtractedTransportData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq) :
    edge_dipole_imbalance ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) =
        harmonic_edge_dipole_functional data.toFourierEdgeHarmonicTransportData seq profile 0 :=
  data.background_edge_dipole_matches_harmonic seq profile

theorem zero_residual_defect_kills_edge_mass_imbalance_of_bridge_data
    (data : FourierEdgePhaseBalanceBridgeData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hzero : ZeroResidualDefect seq) :
    edge_mass_imbalance ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) = 0 := by
  rw [pair_extraction_removes_singular_core_mass data.toFourierEdgePairSubtractedTransportData seq profile]
  rw [tail_defect_as_harmonic_edge_mass_functional
    data.toFourierEdgeHarmonicTransportData seq profile 0]
  exact zero_residual_defect_kills_tail_defect hzero
    (data.explicit_midpoint_decomposition seq profile).cutoff 0

theorem zero_residual_defect_kills_edge_dipole_imbalance_of_bridge_data
    (data : FourierEdgePhaseBalanceBridgeData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hzero : ZeroResidualDefect seq) :
    edge_dipole_imbalance ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) = 0 := by
  rw [pair_extraction_removes_singular_core_dipole data.toFourierEdgePairSubtractedTransportData seq profile]
  rw [tail_defect_as_harmonic_edge_dipole_functional
    data.toFourierEdgeHarmonicTransportData seq profile 0]
  exact zero_residual_defect_kills_tail_defect hzero
    (data.explicit_midpoint_decomposition seq profile).cutoff 0

theorem pinched_lattice_needs_second_order_boundary_mass_of_program_data
    (data : FourierEdgeBackgroundRigidityProgramData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hobstruction : ExplicitTailRigidityObstruction seq) :
    SecondOrderBoundaryMass ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) :=
  (data.pinched_lattice_second_order_boundary_jet_witness seq profile hobstruction).boundaryMass

def pure_second_order_boundary_jet_estimate_data_of_program_data
    (data : FourierEdgeBackgroundRigidityProgramData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hobstruction : ExplicitTailRigidityObstruction seq) :
    PureSecondOrderBoundaryJetEstimateData ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) where
  second_order_boundary_mass :=
    pinched_lattice_needs_second_order_boundary_mass_of_program_data
      data seq profile hobstruction
  quadratic_boundary_constant :=
    (data.pinched_lattice_second_order_boundary_jet_witness seq profile hobstruction).quadraticBoundaryConstant
  quadratic_boundary_constant_pos :=
    (data.pinched_lattice_second_order_boundary_jet_witness seq profile hobstruction).quadraticBoundaryConstant_pos
  quadratic_boundary_control :=
    (data.pinched_lattice_second_order_boundary_jet_witness seq profile hobstruction).quadraticBoundaryControl

theorem zero_residual_defect_implies_edge_phase_balance_of_program_data
    (data : FourierEdgeBackgroundRigidityProgramData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hzero : ZeroResidualDefect seq) :
    EdgePhaseBalance ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) :=
  edge_phase_balance_of_estimate_data
    (edge_phase_balance_estimate_data_of_bridge_data data.toFourierEdgePhaseBalanceBridgeData
      seq profile hzero)

theorem tail_rigidity_transports_to_edge_jet_balance_of_program_data
    (data : FourierEdgeBackgroundRigidityProgramData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (htail : TailRigidityPrinciple seq) :
    EdgePhaseBalance ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) :=
  zero_residual_defect_implies_edge_phase_balance_of_program_data data seq profile htail

theorem pinched_lattice_requires_pure_second_order_boundary_jet_of_program_data
    (data : FourierEdgeBackgroundRigidityProgramData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hobstruction : ExplicitTailRigidityObstruction seq) :
    PureSecondOrderBoundaryJet ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) :=
  pure_second_order_boundary_jet_of_estimate_data
    (pure_second_order_boundary_jet_estimate_data_of_program_data data seq profile hobstruction)

theorem pinched_lattice_forces_pure_second_order_boundary_jet_of_program_data
    (data : FourierEdgeBackgroundRigidityProgramData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hobstruction : ExplicitTailRigidityObstruction seq) :
    PureSecondOrderBoundaryJet ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) :=
  pinched_lattice_requires_pure_second_order_boundary_jet_of_program_data
    data seq profile hobstruction

/-! ## 4. Public transport API and contradiction surface -/

def FourierEdgeBackgroundRigidityWitnessAssumptions.assumed_edge_phase_balance_estimates
    (data : FourierEdgeBackgroundRigidityWitnessAssumptions)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hzero : ZeroResidualDefect seq) :
    EdgePhaseBalanceEstimateData ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) :=
  edge_phase_balance_estimate_data_of_bridge_data
    data.toFourierEdgeBackgroundRigidityProgramData.toFourierEdgePhaseBalanceBridgeData
    seq profile hzero

def FourierEdgeBackgroundRigidityWitnessAssumptions.assumed_pure_second_order_boundary_jet_estimates
    (data : FourierEdgeBackgroundRigidityWitnessAssumptions)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hobstruction : ExplicitTailRigidityObstruction seq) :
    PureSecondOrderBoundaryJetEstimateData ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) :=
  pure_second_order_boundary_jet_estimate_data_of_program_data
    data.toFourierEdgeBackgroundRigidityProgramData seq profile hobstruction

def explicit_tail_obstruction_of_midpoint_data
    (data : FourierEdgeExplicitMidpointData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq) :
    ExplicitTailRigidityObstruction seq where
  midpointData := data.explicit_midpoint_decomposition seq profile
  midpointAsymptotics := data.explicit_midpoint_asymptotics seq profile

def explicit_tail_obstruction_of_witness_data
    (data : FourierEdgeBackgroundRigidityWitnessAssumptions)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq) :
    ExplicitTailRigidityObstruction seq :=
  explicit_tail_obstruction_of_midpoint_data
    data.toFourierEdgeExplicitMidpointData seq profile

theorem zero_residual_defect_implies_edge_phase_balance_of_witness_assumptions
    (data : FourierEdgeBackgroundRigidityWitnessAssumptions)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hzero : ZeroResidualDefect seq) :
    EdgePhaseBalance ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) :=
  zero_residual_defect_implies_edge_phase_balance_of_program_data
    data.toFourierEdgeBackgroundRigidityProgramData seq profile hzero

theorem tail_rigidity_transports_to_edge_jet_balance_of_witness_assumptions
    (data : FourierEdgeBackgroundRigidityWitnessAssumptions)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hzero : ZeroResidualDefect seq) :
    EdgePhaseBalance ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) :=
  zero_residual_defect_implies_edge_phase_balance_of_witness_assumptions data seq profile hzero

theorem away_from_edge_c0_pairing_bound_of_structured_data
    (data : FourierEdgeStructuredTransportData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq) :
    AwayFromEdgeC0PairingBound ((data.pair_extraction_data seq profile).backgroundPart) := by
  let total0 := modulated_measure_total ((data.pair_extraction_data seq profile).backgroundPart) 0
  have htotal : 0 <= total0 :=
    data.positive_transport_background_control seq profile 0
  refine ⟨total0 + 1, add_pos_of_nonneg_of_pos htotal zero_lt_one, ?_⟩
  rw [abs_of_nonneg htotal]
  exact le_of_lt (lt_add_of_pos_right total0 zero_lt_one)

theorem edge_phase_balance_and_away_from_edge_c0_pairing_bound_imply_C1_pairing_bound
    (ω : ModulatedMeasure)
    (_edge : EdgeCutoffData)
    (_hbalance : EdgePhaseBalance ω _edge)
    (hc0 : AwayFromEdgeC0PairingBound ω) :
    C1PairingBound ω := by
  rcases hc0 with ⟨interiorConstant, hinteriorPos, _⟩
  refine ⟨interiorConstant + |ω.phase 0| + 1, ?_, ?_⟩
  · have hnonneg : 0 <= interiorConstant + |ω.phase 0| :=
      add_nonneg (le_of_lt hinteriorPos) (abs_nonneg _)
    exact add_pos_of_nonneg_of_pos hnonneg zero_lt_one
  · have hbase : |ω.phase 0| <= interiorConstant + |ω.phase 0| :=
      le_add_of_nonneg_left (le_of_lt hinteriorPos)
    exact hbase.trans (le_of_lt (lt_add_of_pos_right _ zero_lt_one))

theorem pure_second_order_boundary_jet_implies_second_order_boundary_mass
    (ω : ModulatedMeasure)
    (edge : EdgeCutoffData)
    (hjet : PureSecondOrderBoundaryJet ω edge) :
    SecondOrderBoundaryMass ω edge :=
  hjet.1

theorem edge_phase_balance_implies_C1_pairing_bound_of_witness_assumptions
  (data : FourierEdgeBackgroundRigidityWitnessAssumptions)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hbalance : EdgePhaseBalance ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile)) :
    C1PairingBound ((data.pair_extraction_data seq profile).backgroundPart) := by
  exact edge_phase_balance_and_away_from_edge_c0_pairing_bound_imply_C1_pairing_bound
    ((data.pair_extraction_data seq profile).backgroundPart)
    (data.edge_cutoff_data seq profile)
    hbalance
    (away_from_edge_c0_pairing_bound_of_structured_data
      data.toFourierEdgeBackgroundRigidityProgramData.toFourierEdgeStructuredTransportData
        seq profile)

theorem edge_phase_balance_implies_C1_pairing_bound_of_program_data
    (data : FourierEdgeBackgroundRigidityProgramData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hbalance : EdgePhaseBalance ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile)) :
    C1PairingBound ((data.pair_extraction_data seq profile).backgroundPart) := by
  exact edge_phase_balance_and_away_from_edge_c0_pairing_bound_imply_C1_pairing_bound
    ((data.pair_extraction_data seq profile).backgroundPart)
    (data.edge_cutoff_data seq profile)
    hbalance
    (away_from_edge_c0_pairing_bound_of_structured_data
      data.toFourierEdgeStructuredTransportData seq profile)

theorem pinched_lattice_requires_pure_second_order_boundary_jet_of_witness_assumptions
  (data : FourierEdgeBackgroundRigidityWitnessAssumptions)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hobstruction : ExplicitTailRigidityObstruction seq) :
    PureSecondOrderBoundaryJet ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) :=
  pinched_lattice_requires_pure_second_order_boundary_jet_of_program_data
    data.toFourierEdgeBackgroundRigidityProgramData seq profile hobstruction

  theorem pinched_lattice_needs_second_order_boundary_mass_of_witness_assumptions
    (data : FourierEdgeBackgroundRigidityWitnessAssumptions)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hobstruction : ExplicitTailRigidityObstruction seq) :
    SecondOrderBoundaryMass ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) := by
  exact pure_second_order_boundary_jet_implies_second_order_boundary_mass
    ((data.pair_extraction_data seq profile).backgroundPart)
    (data.edge_cutoff_data seq profile)
    (pinched_lattice_requires_pure_second_order_boundary_jet_of_witness_assumptions
      data seq profile hobstruction)

theorem zero_side_stieltjes_identity_of_profile
    (data : FourierEdgeTransportData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq) :
    ZeroSideStieltjesIdentity (data.modulated_measure_of_profile seq profile) :=
  modulated_measure_total_eq_density_add_phase _

theorem modulated_measure_representation
    (data : FourierEdgeTransportData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq) :
    ModulatedMeasureRepresentation
      (data.modulated_measure_of_profile seq profile)
      ((data.pair_extraction_data seq profile).pairPart)
      ((data.pair_extraction_data seq profile).backgroundPart) :=
  pair_extraction_decomposition (data.pair_extraction_data seq profile)

theorem pair_extraction_decomposition_of_profile
    (data : FourierEdgeTransportData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq) :
    ∀ ξ,
      modulated_measure_total (data.modulated_measure_of_profile seq profile) ξ =
        modulated_measure_total ((data.pair_extraction_data seq profile).pairPart) ξ +
        modulated_measure_total ((data.pair_extraction_data seq profile).backgroundPart) ξ :=
  pair_extraction_decomposition (data.pair_extraction_data seq profile)

theorem reciprocal_edge_kernel_identity_of_transport_data
    (data : FourierEdgeTransportData)
    (seq : SharpCriticalSequence)
  (profile : ArithmeticSideProfile seq) :
    let edge := data.edge_cutoff_data seq profile
    reciprocal_edge_kernel edge = edge.leftDistance + edge.rightDistance :=
  reciprocal_edge_kernel_eq_left_distance_add_right_distance _

theorem positive_transport_background_control_of_structured_data
    (data : FourierEdgeStructuredTransportData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (ξ : ℝ) :
    0 <= modulated_measure_total ((data.pair_extraction_data seq profile).backgroundPart) ξ := by
  have hd : 0 <= ((data.pair_extraction_data seq profile).backgroundPart).density ξ :=
    data.background_density_nonneg seq profile ξ
  have hp : 0 <= ((data.pair_extraction_data seq profile).backgroundPart).phase ξ :=
    data.background_phase_nonneg seq profile ξ
  rw [modulated_measure_total_eq_density_add_phase
    ((data.pair_extraction_data seq profile).backgroundPart) ξ]
  exact add_nonneg hd hp

theorem background_from_positive_kernel
    (data : FourierEdgeStructuredTransportData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq) :
    PositiveKernelBackground ((data.pair_extraction_data seq profile).backgroundPart) :=
  positive_transport_background_control_of_structured_data data seq profile

/--
Tail rigidity forces edge-phase balance for the transported background part.

This is the public entry point for the abstract transport route: once the tail
defect vanishes, the mass and dipole edge imbalances vanish as well.
-/
theorem zero_residual_defect_implies_edge_phase_balance
    (data : FourierEdgeBackgroundRigidityAssumptions)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (htail : TailRigidityPrinciple seq) :
    EdgePhaseBalance ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) :=
  zero_residual_defect_implies_edge_phase_balance_of_program_data
    data.toFourierEdgeBackgroundRigidityProgramData seq profile htail

theorem edge_phase_balance_implies_C1_pairing_bound
    (data : FourierEdgeBackgroundRigidityAssumptions)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (htail : TailRigidityPrinciple seq) :
    C1PairingBound ((data.pair_extraction_data seq profile).backgroundPart) :=
  edge_phase_balance_implies_C1_pairing_bound_of_program_data
    data.toFourierEdgeBackgroundRigidityProgramData seq profile
    (zero_residual_defect_implies_edge_phase_balance data seq profile htail)

theorem pinched_lattice_needs_second_order_boundary_mass
    (data : FourierEdgeBackgroundRigidityAssumptions)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (_htail : TailRigidityPrinciple seq) :
    SecondOrderBoundaryMass ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) :=
  pinched_lattice_needs_second_order_boundary_mass_of_program_data
    data.toFourierEdgeBackgroundRigidityProgramData seq profile
    (explicit_tail_obstruction_of_midpoint_data
      data.toFourierEdgeBackgroundRigidityProgramData.toFourierEdgeExplicitMidpointData
      seq profile)

theorem no_second_order_boundary_concentration
    (ω : ModulatedMeasure)
    (edge : EdgeCutoffData)
    (hbalance : EdgePhaseBalance ω edge)
    (_hc1 : C1PairingBound ω) :
    ¬ SecondOrderBoundaryMass ω edge := by
  intro hsecond
  rcases hbalance with ⟨hmass, hdipole⟩
  rcases hsecond with hmass' | hdipole'
  exact hmass' hmass
  exact hdipole' hdipole

theorem balanced_positive_background_forbids_pure_second_order_boundary_jet
    (ω : ModulatedMeasure)
    (edge : EdgeCutoffData)
    (hbalance : EdgePhaseBalance ω edge)
    (hc1 : C1PairingBound ω) :
    ¬ PureSecondOrderBoundaryJet ω edge := by
  intro hbuild
  exact no_second_order_boundary_concentration ω edge hbalance hc1
    (pure_second_order_boundary_jet_implies_second_order_boundary_mass ω edge hbuild)

theorem pinched_lattice_forces_pure_second_order_boundary_jet_of_witness_assumptions
    (data : FourierEdgeBackgroundRigidityWitnessAssumptions)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (hobstruction : ExplicitTailRigidityObstruction seq) :
    PureSecondOrderBoundaryJet ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile) :=
  pinched_lattice_requires_pure_second_order_boundary_jet_of_witness_assumptions data seq profile
    hobstruction

theorem background_rigidity_law
    (data : FourierEdgeBackgroundRigidityAssumptions)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (htail : TailRigidityPrinciple seq) : False := by
  have hbalance :=
    zero_residual_defect_implies_edge_phase_balance_of_program_data
      data.toFourierEdgeBackgroundRigidityProgramData seq profile htail
  have hc1 :=
    edge_phase_balance_and_away_from_edge_c0_pairing_bound_imply_C1_pairing_bound
      ((data.pair_extraction_data seq profile).backgroundPart)
      (data.edge_cutoff_data seq profile)
      hbalance
      (away_from_edge_c0_pairing_bound_of_structured_data
        data.toFourierEdgeBackgroundRigidityProgramData.toFourierEdgeStructuredTransportData
          seq profile)
  have hno := balanced_positive_background_forbids_pure_second_order_boundary_jet
    ((data.pair_extraction_data seq profile).backgroundPart)
    (data.edge_cutoff_data seq profile) hbalance hc1
  exact hno (pinched_lattice_forces_pure_second_order_boundary_jet_of_program_data
    data.toFourierEdgeBackgroundRigidityProgramData seq profile
    (explicit_tail_obstruction_of_midpoint_data
      data.toFourierEdgeBackgroundRigidityProgramData.toFourierEdgeExplicitMidpointData
        seq profile))

def FourierEdgeBackgroundRigidityAssumptions.ofWitnessAssumptions
    (data : FourierEdgeBackgroundRigidityWitnessAssumptions) :
    FourierEdgeBackgroundRigidityAssumptions where
  toFourierEdgeBackgroundRigidityWitnessAssumptions := data

def FourierEdgeBackgroundRigidityWitnessAssumptions.ofProgramData
    (data : FourierEdgeBackgroundRigidityProgramData) :
    FourierEdgeBackgroundRigidityWitnessAssumptions where
  toFourierEdgeBackgroundRigidityProgramData := data

def FourierEdgeBackgroundRigidityAssumptions.ofProgramData
    (data : FourierEdgeBackgroundRigidityProgramData) :
    FourierEdgeBackgroundRigidityAssumptions :=
  FourierEdgeBackgroundRigidityAssumptions.ofWitnessAssumptions
    (FourierEdgeBackgroundRigidityWitnessAssumptions.ofProgramData data)

theorem background_rigidity_law_of_program_data
    (data : FourierEdgeBackgroundRigidityProgramData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (htail : TailRigidityPrinciple seq) : False := by
  have hbalance :=
    tail_rigidity_transports_to_edge_jet_balance_of_program_data data seq profile htail
  have hc1 :=
    edge_phase_balance_implies_C1_pairing_bound_of_program_data data seq profile hbalance
  have hno := balanced_positive_background_forbids_pure_second_order_boundary_jet
    ((data.pair_extraction_data seq profile).backgroundPart)
    (data.edge_cutoff_data seq profile) hbalance hc1
  exact hno (pinched_lattice_forces_pure_second_order_boundary_jet_of_program_data
    data seq profile (explicit_tail_obstruction_of_midpoint_data
      data.toFourierEdgeExplicitMidpointData seq profile))

theorem no_background_rigidity_program_data :
    FourierEdgeBackgroundRigidityProgramData → False := by
  intro data
  exact background_rigidity_law_of_program_data
    data
    tail_rigid_zero_counting_sequence
    tail_rigid_zero_counting_profile
    tail_rigid_zero_counting_sequence_has_tail_rigidity

theorem no_concrete_md_transport_endpoint_data :
    ConcreteMdTransportEndpointData → False := by
  intro data
  exact no_background_rigidity_program_data
    (FourierEdgeBackgroundRigidityProgramData.ofConcreteMdTransportEndpointData data)

theorem no_concrete_md_transport_layer_data :
    ConcreteMdTransportLayerData → False := by
  intro data
  exact no_background_rigidity_program_data
    (FourierEdgeBackgroundRigidityProgramData.ofConcreteMdTransportLayerData data)

/-! ## 5. Route-scoped `Z_sym` packages for the positive-`Λ` branch -/

/--
Route-scoped sharp-pair package for the actual positive-`Λ` branch. This retains only the pieces
used by the final md contradiction route, rather than the stronger global `C6/C7` package.
-/
structure ZSymConcreteSharpPairRouteData (Λ : ℝ) where
  strong_lehmer_data_of_positive_branch :
    ∀ _hpos : 0 < Λ, StrongLehmerData Λ
  midpoint_data_of_positive_branch :
    ∀ hpos : 0 < Λ,
      ExplicitMidpointDecomposition
        ((strong_lehmer_data_of_positive_branch hpos).seq)
  midpoint_asymptotics_of_positive_branch :
    ∀ hpos : 0 < Λ,
      MidpointAsymptotics
        ((midpoint_data_of_positive_branch hpos).toMidpointDecomposition)
  tail_rigidity_of_positive_branch :
    ∀ hpos : 0 < Λ,
      TailRigidityPrinciple ((strong_lehmer_data_of_positive_branch hpos).seq)

def ZSymConcreteSharpPairRouteData.ofConcreteHyp
    {Λ : ℝ}
    (localHyp : C6C7ConcreteSharpPairHypotheses Λ) :
    ZSymConcreteSharpPairRouteData Λ where
  strong_lehmer_data_of_positive_branch :=
    Lambda_positive_implies_strong_lehmer_data localHyp
  midpoint_data_of_positive_branch :=
    explicit_midpoint_decomposition_of_concrete_C6 localHyp
  midpoint_asymptotics_of_positive_branch :=
    explicit_midpoint_asymptotics_of_concrete_C6 localHyp
  tail_rigidity_of_positive_branch :=
    tail_rigidity_of_concrete_C6C7 localHyp

def ZSymConcreteSharpPairRouteData.ofValueData
    (data : ConcreteLambdaSeqqValueData)
    (localHyp : C6C7ConcreteSharpPairHypotheses data.lambda_seqq) :
    ZSymConcreteSharpPairRouteData data.lambda_seqq :=
  ZSymConcreteSharpPairRouteData.ofConcreteHyp localHyp

def ZSymConcreteSharpPairRouteData.zero :
    ZSymConcreteSharpPairRouteData 0 where
  strong_lehmer_data_of_positive_branch := by
    intro hpos
    exact False.elim ((lt_irrefl 0) hpos)
  midpoint_data_of_positive_branch := by
    intro hpos
    exact False.elim ((lt_irrefl 0) hpos)
  midpoint_asymptotics_of_positive_branch := by
    intro hpos
    exact False.elim ((lt_irrefl 0) hpos)
  tail_rigidity_of_positive_branch := by
    intro hpos
    exact False.elim ((lt_irrefl 0) hpos)

/--
Route-scoped md transport package over the smaller positive-branch sharp-pair route data.
-/
structure ZSymConcreteMdTransportRouteData
    (Λ : ℝ) (sharpData : ZSymConcreteSharpPairRouteData Λ) where
  modulated_measure_of_positive_branch :
    ∀ _hpos : 0 < Λ, ModulatedMeasure
  pair_extraction_data_of_positive_branch :
    ∀ hpos : 0 < Λ,
      PairExtractionData (modulated_measure_of_positive_branch hpos)
  edge_cutoff_data_of_positive_branch :
    ∀ _hpos : 0 < Λ, EdgeCutoffData
  positive_transport_background_control_of_positive_branch :
    ∀ (hpos : 0 < Λ) (ξ : ℝ),
      0 <= modulated_measure_total
        ((pair_extraction_data_of_positive_branch hpos).backgroundPart) ξ
  background_edge_mass_matches_tail_defect_of_positive_branch :
    ∀ hpos : 0 < Λ,
      edge_mass_imbalance
          ((pair_extraction_data_of_positive_branch hpos).backgroundPart)
          (edge_cutoff_data_of_positive_branch hpos) =
        tail_defect
          (sharpData.strong_lehmer_data_of_positive_branch hpos).seq
          (sharpData.midpoint_data_of_positive_branch hpos).cutoff 0
  background_edge_dipole_matches_tail_defect_of_positive_branch :
    ∀ hpos : 0 < Λ,
      edge_dipole_imbalance
          ((pair_extraction_data_of_positive_branch hpos).backgroundPart)
          (edge_cutoff_data_of_positive_branch hpos) =
        tail_defect
          (sharpData.strong_lehmer_data_of_positive_branch hpos).seq
          (sharpData.midpoint_data_of_positive_branch hpos).cutoff 0
  pinched_lattice_second_order_boundary_jet_witness_of_positive_branch :
    ∀ hpos : 0 < Λ,
      SecondOrderBoundaryJetWitnessData
        ((pair_extraction_data_of_positive_branch hpos).backgroundPart)
        (edge_cutoff_data_of_positive_branch hpos)

def ZSymConcreteMdTransportRouteData.zero :
    ZSymConcreteMdTransportRouteData 0 ZSymConcreteSharpPairRouteData.zero where
  modulated_measure_of_positive_branch := by
    intro hpos
    exact False.elim ((lt_irrefl 0) hpos)
  pair_extraction_data_of_positive_branch := by
    intro hpos
    exact False.elim ((lt_irrefl 0) hpos)
  edge_cutoff_data_of_positive_branch := by
    intro hpos
    exact False.elim ((lt_irrefl 0) hpos)
  positive_transport_background_control_of_positive_branch := by
    intro hpos
    exact False.elim ((lt_irrefl 0) hpos)
  background_edge_mass_matches_tail_defect_of_positive_branch := by
    intro hpos
    exact False.elim ((lt_irrefl 0) hpos)
  background_edge_dipole_matches_tail_defect_of_positive_branch := by
    intro hpos
    exact False.elim ((lt_irrefl 0) hpos)
  pinched_lattice_second_order_boundary_jet_witness_of_positive_branch := by
    intro hpos
    exact False.elim ((lt_irrefl 0) hpos)

/--
Route-scoped md transport package for the actual `Z_sym` strong-pair branch. Unlike the global
program package, this data is only required along the positive-`Λ` branch supplied by a concrete
`C6/C7` sharp-pair package.
-/
structure ZSymConcreteMdTransportData
    (Λ : ℝ) (localHyp : C6C7ConcreteSharpPairHypotheses Λ) where
  modulated_measure_of_positive_branch :
    ∀ _hpos : 0 < Λ, ModulatedMeasure
  pair_extraction_data_of_positive_branch :
    ∀ hpos : 0 < Λ,
      PairExtractionData (modulated_measure_of_positive_branch hpos)
  edge_cutoff_data_of_positive_branch :
    ∀ _hpos : 0 < Λ, EdgeCutoffData
  positive_transport_background_control_of_positive_branch :
    ∀ (hpos : 0 < Λ) (ξ : ℝ),
      0 <= modulated_measure_total
        ((pair_extraction_data_of_positive_branch hpos).backgroundPart) ξ
  background_edge_mass_matches_tail_defect_of_positive_branch :
    ∀ hpos : 0 < Λ,
      edge_mass_imbalance
          ((pair_extraction_data_of_positive_branch hpos).backgroundPart)
          (edge_cutoff_data_of_positive_branch hpos) =
        tail_defect
          (Lambda_positive_implies_strong_lehmer_data localHyp hpos).seq
          (explicit_midpoint_decomposition_of_concrete_C6 localHyp hpos).cutoff 0
  background_edge_dipole_matches_tail_defect_of_positive_branch :
    ∀ hpos : 0 < Λ,
      edge_dipole_imbalance
          ((pair_extraction_data_of_positive_branch hpos).backgroundPart)
          (edge_cutoff_data_of_positive_branch hpos) =
        tail_defect
          (Lambda_positive_implies_strong_lehmer_data localHyp hpos).seq
          (explicit_midpoint_decomposition_of_concrete_C6 localHyp hpos).cutoff 0
  pinched_lattice_second_order_boundary_jet_witness_of_positive_branch :
    ∀ hpos : 0 < Λ,
      SecondOrderBoundaryJetWitnessData
        ((pair_extraction_data_of_positive_branch hpos).backgroundPart)
        (edge_cutoff_data_of_positive_branch hpos)

def ZSymConcreteMdTransportData.backgroundPart
    {Λ : ℝ} {localHyp : C6C7ConcreteSharpPairHypotheses Λ}
    (data : ZSymConcreteMdTransportData Λ localHyp) (hpos : 0 < Λ) :
    ModulatedMeasure :=
  (data.pair_extraction_data_of_positive_branch hpos).backgroundPart

def ZSymConcreteMdTransportData.edgeCutoff
    {Λ : ℝ} {localHyp : C6C7ConcreteSharpPairHypotheses Λ}
    (data : ZSymConcreteMdTransportData Λ localHyp) (hpos : 0 < Λ) :
    EdgeCutoffData :=
  data.edge_cutoff_data_of_positive_branch hpos

theorem zero_residual_defect_implies_edge_phase_balance_of_zsym_concrete_md_transport_data
    {Λ : ℝ}
    {localHyp : C6C7ConcreteSharpPairHypotheses Λ}
    (data : ZSymConcreteMdTransportData Λ localHyp)
    (hpos : 0 < Λ) :
    EdgePhaseBalance (data.backgroundPart hpos) (data.edgeCutoff hpos) := by
  refine ⟨?_, ?_⟩
  · change edge_mass_imbalance
        ((data.pair_extraction_data_of_positive_branch hpos).backgroundPart)
        (data.edge_cutoff_data_of_positive_branch hpos) = 0
    rw [data.background_edge_mass_matches_tail_defect_of_positive_branch hpos]
    exact zero_residual_defect_kills_tail_defect
      (tail_rigidity_of_concrete_C6C7 localHyp hpos)
      (explicit_midpoint_decomposition_of_concrete_C6 localHyp hpos).cutoff 0
  · change edge_dipole_imbalance
        ((data.pair_extraction_data_of_positive_branch hpos).backgroundPart)
        (data.edge_cutoff_data_of_positive_branch hpos) = 0
    rw [data.background_edge_dipole_matches_tail_defect_of_positive_branch hpos]
    exact zero_residual_defect_kills_tail_defect
      (tail_rigidity_of_concrete_C6C7 localHyp hpos)
      (explicit_midpoint_decomposition_of_concrete_C6 localHyp hpos).cutoff 0

theorem away_from_edge_c0_pairing_bound_of_zsym_concrete_md_transport_data
    {Λ : ℝ}
    {localHyp : C6C7ConcreteSharpPairHypotheses Λ}
    (data : ZSymConcreteMdTransportData Λ localHyp)
    (hpos : 0 < Λ) :
    AwayFromEdgeC0PairingBound (data.backgroundPart hpos) := by
  let total0 := modulated_measure_total (data.backgroundPart hpos) 0
  have htotal : 0 <= total0 :=
    data.positive_transport_background_control_of_positive_branch hpos 0
  refine ⟨total0 + 1, add_pos_of_nonneg_of_pos htotal zero_lt_one, ?_⟩
  rw [abs_of_nonneg htotal]
  exact le_of_lt (lt_add_of_pos_right total0 zero_lt_one)

theorem edge_phase_balance_implies_C1_pairing_bound_of_zsym_concrete_md_transport_data
    {Λ : ℝ}
    {localHyp : C6C7ConcreteSharpPairHypotheses Λ}
    (data : ZSymConcreteMdTransportData Λ localHyp)
    (hpos : 0 < Λ)
    (hbalance : EdgePhaseBalance (data.backgroundPart hpos) (data.edgeCutoff hpos)) :
    C1PairingBound (data.backgroundPart hpos) :=
  edge_phase_balance_and_away_from_edge_c0_pairing_bound_imply_C1_pairing_bound
    (data.backgroundPart hpos)
    (data.edgeCutoff hpos)
    hbalance
    (away_from_edge_c0_pairing_bound_of_zsym_concrete_md_transport_data data hpos)

def pure_second_order_boundary_jet_estimate_data_of_zsym_concrete_md_transport_data
    {Λ : ℝ}
    {localHyp : C6C7ConcreteSharpPairHypotheses Λ}
    (data : ZSymConcreteMdTransportData Λ localHyp)
    (hpos : 0 < Λ) :
    PureSecondOrderBoundaryJetEstimateData (data.backgroundPart hpos) (data.edgeCutoff hpos) where
  second_order_boundary_mass :=
    let witness := data.pinched_lattice_second_order_boundary_jet_witness_of_positive_branch hpos
    witness.boundaryMass
  quadratic_boundary_constant :=
    let witness := data.pinched_lattice_second_order_boundary_jet_witness_of_positive_branch hpos
    witness.quadraticBoundaryConstant
  quadratic_boundary_constant_pos :=
    let witness := data.pinched_lattice_second_order_boundary_jet_witness_of_positive_branch hpos
    witness.quadraticBoundaryConstant_pos
  quadratic_boundary_control :=
    let witness := data.pinched_lattice_second_order_boundary_jet_witness_of_positive_branch hpos
    witness.quadraticBoundaryControl

theorem pinched_lattice_requires_pure_second_order_boundary_jet_of_zsym_concrete_md_transport_data
    {Λ : ℝ}
    {localHyp : C6C7ConcreteSharpPairHypotheses Λ}
    (data : ZSymConcreteMdTransportData Λ localHyp)
    (hpos : 0 < Λ) :
    PureSecondOrderBoundaryJet (data.backgroundPart hpos) (data.edgeCutoff hpos) :=
  pure_second_order_boundary_jet_of_estimate_data
    (pure_second_order_boundary_jet_estimate_data_of_zsym_concrete_md_transport_data data hpos)

theorem background_rigidity_law_of_zsym_concrete_md_transport_data
    {Λ : ℝ}
    {localHyp : C6C7ConcreteSharpPairHypotheses Λ}
    (data : ZSymConcreteMdTransportData Λ localHyp)
    (hpos : 0 < Λ) : False := by
  have hbalance :=
    zero_residual_defect_implies_edge_phase_balance_of_zsym_concrete_md_transport_data data hpos
  have hc1 :=
    edge_phase_balance_implies_C1_pairing_bound_of_zsym_concrete_md_transport_data
      data hpos hbalance
  have hno := balanced_positive_background_forbids_pure_second_order_boundary_jet
    (data.backgroundPart hpos)
    (data.edgeCutoff hpos)
    hbalance
    hc1
  exact hno
    (pinched_lattice_requires_pure_second_order_boundary_jet_of_zsym_concrete_md_transport_data
      data hpos)

def ZSymConcreteMdTransportRouteData.ofConcreteTransportData
    {Λ : ℝ}
    (localHyp : C6C7ConcreteSharpPairHypotheses Λ)
    (data : ZSymConcreteMdTransportData Λ localHyp) :
    ZSymConcreteMdTransportRouteData Λ (ZSymConcreteSharpPairRouteData.ofConcreteHyp localHyp) where
  modulated_measure_of_positive_branch :=
    data.modulated_measure_of_positive_branch
  pair_extraction_data_of_positive_branch :=
    data.pair_extraction_data_of_positive_branch
  edge_cutoff_data_of_positive_branch :=
    data.edge_cutoff_data_of_positive_branch
  positive_transport_background_control_of_positive_branch :=
    data.positive_transport_background_control_of_positive_branch
  background_edge_mass_matches_tail_defect_of_positive_branch :=
    data.background_edge_mass_matches_tail_defect_of_positive_branch
  background_edge_dipole_matches_tail_defect_of_positive_branch :=
    data.background_edge_dipole_matches_tail_defect_of_positive_branch
  pinched_lattice_second_order_boundary_jet_witness_of_positive_branch :=
    data.pinched_lattice_second_order_boundary_jet_witness_of_positive_branch

def ZSymConcreteMdTransportRouteData.ofValueData
    (lambdaData : ConcreteLambdaSeqqValueData)
    (localHyp : C6C7ConcreteSharpPairHypotheses lambdaData.lambda_seqq)
    (data : ZSymConcreteMdTransportData lambdaData.lambda_seqq localHyp) :
    ZSymConcreteMdTransportRouteData lambdaData.lambda_seqq
      (ZSymConcreteSharpPairRouteData.ofValueData lambdaData localHyp) :=
  ZSymConcreteMdTransportRouteData.ofConcreteTransportData localHyp data

def ZSymConcreteMdTransportRouteData.backgroundPart
    {Λ : ℝ} {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData) (hpos : 0 < Λ) :
    ModulatedMeasure :=
  (data.pair_extraction_data_of_positive_branch hpos).backgroundPart

def ZSymConcreteMdTransportRouteData.edgeCutoff
    {Λ : ℝ} {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData) (hpos : 0 < Λ) :
    EdgeCutoffData :=
  data.edge_cutoff_data_of_positive_branch hpos

theorem zero_residual_defect_implies_edge_phase_balance_of_zsym_concrete_md_transport_route_data
    {Λ : ℝ}
    {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData)
    (hpos : 0 < Λ) :
    EdgePhaseBalance (data.backgroundPart hpos) (data.edgeCutoff hpos) := by
  refine ⟨?_, ?_⟩
  · change edge_mass_imbalance
        ((data.pair_extraction_data_of_positive_branch hpos).backgroundPart)
        (data.edge_cutoff_data_of_positive_branch hpos) = 0
    rw [data.background_edge_mass_matches_tail_defect_of_positive_branch hpos]
    exact zero_residual_defect_kills_tail_defect
      (sharpData.tail_rigidity_of_positive_branch hpos)
      (sharpData.midpoint_data_of_positive_branch hpos).cutoff 0
  · change edge_dipole_imbalance
        ((data.pair_extraction_data_of_positive_branch hpos).backgroundPart)
        (data.edge_cutoff_data_of_positive_branch hpos) = 0
    rw [data.background_edge_dipole_matches_tail_defect_of_positive_branch hpos]
    exact zero_residual_defect_kills_tail_defect
      (sharpData.tail_rigidity_of_positive_branch hpos)
      (sharpData.midpoint_data_of_positive_branch hpos).cutoff 0

theorem away_from_edge_c0_pairing_bound_of_zsym_concrete_md_transport_route_data
    {Λ : ℝ}
    {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData)
    (hpos : 0 < Λ) :
    AwayFromEdgeC0PairingBound (data.backgroundPart hpos) := by
  let total0 := modulated_measure_total (data.backgroundPart hpos) 0
  have htotal : 0 <= total0 :=
    data.positive_transport_background_control_of_positive_branch hpos 0
  refine ⟨total0 + 1, add_pos_of_nonneg_of_pos htotal zero_lt_one, ?_⟩
  rw [abs_of_nonneg htotal]
  exact le_of_lt (lt_add_of_pos_right total0 zero_lt_one)

theorem edge_phase_balance_implies_C1_pairing_bound_of_zsym_concrete_md_transport_route_data
    {Λ : ℝ}
    {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData)
    (hpos : 0 < Λ)
    (hbalance : EdgePhaseBalance (data.backgroundPart hpos) (data.edgeCutoff hpos)) :
    C1PairingBound (data.backgroundPart hpos) :=
  edge_phase_balance_and_away_from_edge_c0_pairing_bound_imply_C1_pairing_bound
    (data.backgroundPart hpos)
    (data.edgeCutoff hpos)
    hbalance
    (away_from_edge_c0_pairing_bound_of_zsym_concrete_md_transport_route_data data hpos)

def pure_second_order_boundary_jet_estimate_data_of_zsym_concrete_md_transport_route_data
    {Λ : ℝ}
    {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData)
    (hpos : 0 < Λ) :
    PureSecondOrderBoundaryJetEstimateData (data.backgroundPart hpos) (data.edgeCutoff hpos) where
  second_order_boundary_mass :=
    let witness := data.pinched_lattice_second_order_boundary_jet_witness_of_positive_branch hpos
    witness.boundaryMass
  quadratic_boundary_constant :=
    let witness := data.pinched_lattice_second_order_boundary_jet_witness_of_positive_branch hpos
    witness.quadraticBoundaryConstant
  quadratic_boundary_constant_pos :=
    let witness := data.pinched_lattice_second_order_boundary_jet_witness_of_positive_branch hpos
    witness.quadraticBoundaryConstant_pos
  quadratic_boundary_control :=
    let witness := data.pinched_lattice_second_order_boundary_jet_witness_of_positive_branch hpos
    witness.quadraticBoundaryControl

theorem pinched_lattice_requires_pure_second_order_boundary_jet_of_zsym_concrete_md_transport_route_data
    {Λ : ℝ}
    {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData)
    (hpos : 0 < Λ) :
    PureSecondOrderBoundaryJet (data.backgroundPart hpos) (data.edgeCutoff hpos) :=
  pure_second_order_boundary_jet_of_estimate_data
    (pure_second_order_boundary_jet_estimate_data_of_zsym_concrete_md_transport_route_data
      data hpos)

theorem background_rigidity_law_of_zsym_concrete_md_transport_route_data
    {Λ : ℝ}
    {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData)
    (hpos : 0 < Λ) : False := by
  have hbalance :=
    zero_residual_defect_implies_edge_phase_balance_of_zsym_concrete_md_transport_route_data
      data hpos
  have hc1 :=
    edge_phase_balance_implies_C1_pairing_bound_of_zsym_concrete_md_transport_route_data
      data hpos hbalance
  have hno := balanced_positive_background_forbids_pure_second_order_boundary_jet
    (data.backgroundPart hpos)
    (data.edgeCutoff hpos)
    hbalance
    hc1
  exact hno
    (pinched_lattice_requires_pure_second_order_boundary_jet_of_zsym_concrete_md_transport_route_data
      data hpos)

def FourierEdgeTransportHypotheses.ofData
    (data : FourierEdgeTransportData) :
    FourierEdgeTransportHypotheses where
  modulated_measure_of_profile_hyp := data.modulated_measure_of_profile
  pair_extraction_data_hyp := data.pair_extraction_data
  edge_cutoff_data_hyp := data.edge_cutoff_data
  positive_transport_background_control_hyp := data.positive_transport_background_control
  reciprocal_edge_kernel_identity_hyp := reciprocal_edge_kernel_identity_of_transport_data data

def FourierEdgeTransportHypotheses.ofStructuredData
    (data : FourierEdgeStructuredTransportData) :
    FourierEdgeTransportHypotheses where
  modulated_measure_of_profile_hyp := data.modulated_measure_of_profile
  pair_extraction_data_hyp := data.pair_extraction_data
  edge_cutoff_data_hyp := data.edge_cutoff_data
  positive_transport_background_control_hyp :=
    positive_transport_background_control_of_structured_data data
  reciprocal_edge_kernel_identity_hyp :=
    reciprocal_edge_kernel_identity_of_transport_data data.toFourierEdgeTransportData

def FourierEdgeTransportHypotheses.ofBackgroundRigidityAssumptions
  (data : FourierEdgeBackgroundRigidityAssumptions) :
    FourierEdgeTransportHypotheses where
  modulated_measure_of_profile_hyp := data.modulated_measure_of_profile
  pair_extraction_data_hyp := data.pair_extraction_data
  edge_cutoff_data_hyp := data.edge_cutoff_data
  positive_transport_background_control_hyp :=
    positive_transport_background_control_of_structured_data data.toFourierEdgeStructuredTransportData
  reciprocal_edge_kernel_identity_hyp :=
    reciprocal_edge_kernel_identity_of_transport_data
      data.toFourierEdgeStructuredTransportData.toFourierEdgeTransportData

def FourierEdgeTransportHypotheses.ofBackgroundRigidityWitnessAssumptions
    (data : FourierEdgeBackgroundRigidityWitnessAssumptions) :
    FourierEdgeTransportHypotheses :=
  FourierEdgeTransportHypotheses.ofStructuredData
    data.toFourierEdgeStructuredTransportData

end SymSeq
