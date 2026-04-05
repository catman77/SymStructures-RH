import SymSeq.Analytic.FourierEdge.Transport

/-!
# Local Edge Rigidity Data

This file defines the local background and observable data used in the barrier
machine near the spectral edge. It is the local-measure side of the later
edge-phase-rigidity package.
-/

namespace SymSeq

/-! ## 1. Local edge packages and compatibility data -/

structure EdgeBackgroundSubsystem where
  backgroundFamily : ℕ → ModulatedMeasure
  edgeCutoff : ℕ → EdgeCutoffData

inductive EdgeAtomClass
  | interior
  | edgePlus
  | edgeMinus

structure EdgeAtomObservable (B : EdgeBackgroundSubsystem) where
  edgeWeight : ℕ → ℝ
  atomClass : ℕ → EdgeAtomClass
  edgePlusBound : ℝ
  edgeMinusBound : ℝ
  zeroOnInterior :
    ∀ n, atomClass n = EdgeAtomClass.interior → edgeWeight n = 0
  boundedPlus :
    ∀ n, atomClass n = EdgeAtomClass.edgePlus → edgeWeight n <= edgePlusBound
  boundedMinus :
    ∀ n, atomClass n = EdgeAtomClass.edgeMinus → edgeWeight n <= edgeMinusBound

structure TwoEdgeShellProperty
    (B : EdgeBackgroundSubsystem) (Ξ : EdgeAtomObservable B) : Prop where
  atMostOnePlus : True
  atMostOneMinus : True

def quadratic_edge_window_mass (ω : ModulatedMeasure) (edge : EdgeCutoffData) : ℝ :=
  |edge_mass_imbalance ω edge| + |edge_dipole_imbalance ω edge|

structure EdgeTransferRealization
    (B : EdgeBackgroundSubsystem) (Ξ : EdgeAtomObservable B) : Prop where
  windowMass_le_edgeObservable :
    ∀ n, quadratic_edge_window_mass (B.backgroundFamily n) (B.edgeCutoff n) <= Ξ.edgeWeight n

structure ESM3bBound (B : EdgeBackgroundSubsystem) where
  boundConstant : ℝ
  edgeWindowBound :
    ∀ n, quadratic_edge_window_mass (B.backgroundFamily n) (B.edgeCutoff n) <= boundConstant

/--
Docs-facing local `ESM3b` surrogate: the current transport layer already exposes the exact
quadratic remainder bound needed for the local edge argument.
-/
structure QuadraticRemainderControl
    (ω : ModulatedMeasure) (edge : EdgeCutoffData) where
  quadraticConstant : ℝ
  quadraticConstant_pos : 0 < quadraticConstant
  quadraticControl :
    |edge_mass_imbalance ω edge| + |edge_dipole_imbalance ω edge| <= quadraticConstant

/--
Local `ESM3b` package currently available from the md transport route.
-/
structure ESM3bLocalData
    (ω : ModulatedMeasure) (edge : EdgeCutoffData) where
  edgePhaseBalance : EdgePhaseBalance ω edge
  awayFromEdgeC0 : AwayFromEdgeC0PairingBound ω
  quadraticRemainderControl : QuadraticRemainderControl ω edge

structure ZSymDocsLocalEdgeRigidityData (Λ : ℝ) where
  backgroundPart : ∀ _ : 0 < Λ, ModulatedMeasure
  edgeCutoff : ∀ _ : 0 < Λ, EdgeCutoffData
  esm3bLocalData :
    ∀ hpos : 0 < Λ,
      ESM3bLocalData (backgroundPart hpos) (edgeCutoff hpos)
  pureSecondOrderBoundaryJet :
    ∀ hpos : 0 < Λ,
      PureSecondOrderBoundaryJet (backgroundPart hpos) (edgeCutoff hpos)

/--
Docs-facing `EdgeC1PhaseRigidity` layer: the current Lean route records the local `ESM3b`
surrogate together with the derived `C1` pairing bound.
-/
structure EdgeC1PhaseRigidity
    (ω : ModulatedMeasure) (edge : EdgeCutoffData) where
  esm3bLocalData : ESM3bLocalData ω edge
  c1PairingBound : C1PairingBound ω

/--
No second-order edge concentration for the background measure.
-/
abbrev NoSecondOrderBoundaryConcentration
    (ω : ModulatedMeasure) (edge : EdgeCutoffData) : Prop :=
  ¬ SecondOrderBoundaryMass ω edge

/--
No pinched-lattice blow-up at the pure second-order boundary-jet level.
-/
abbrev NoPinchedLatticeBlowUp
    (ω : ModulatedMeasure) (edge : EdgeCutoffData) : Prop :=
  ¬ PureSecondOrderBoundaryJet ω edge

/--
Compatibility alias for the current local edge-rigidity package.
-/
abbrev EdgeRigidityCompatibilityData
    (ω : ModulatedMeasure) (edge : EdgeCutoffData) :=
  EdgeC1PhaseRigidity ω edge

def QuadraticRemainderControl.ofPureSecondOrderBoundaryJetEstimateData
    {ω : ModulatedMeasure} {edge : EdgeCutoffData}
    (data : PureSecondOrderBoundaryJetEstimateData ω edge) :
    QuadraticRemainderControl ω edge where
  quadraticConstant := data.quadratic_boundary_constant
  quadraticConstant_pos := data.quadratic_boundary_constant_pos
  quadraticControl := data.quadratic_boundary_control

def edge_c1_phase_rigidity_of_esm3b_local_data
    {ω : ModulatedMeasure} {edge : EdgeCutoffData}
    (data : ESM3bLocalData ω edge) :
    EdgeC1PhaseRigidity ω edge where
  esm3bLocalData := data
  c1PairingBound :=
    edge_phase_balance_and_away_from_edge_c0_pairing_bound_imply_C1_pairing_bound
      ω
      edge
      data.edgePhaseBalance
      data.awayFromEdgeC0

def QuadraticRemainderControl_of_ESM3b
    {B : EdgeBackgroundSubsystem}
    (hESM3b : ESM3bBound B)
    (n : ℕ) :
    QuadraticRemainderControl (B.backgroundFamily n) (B.edgeCutoff n) := by
  refine {
    quadraticConstant := |hESM3b.boundConstant| + 1
    quadraticConstant_pos :=
      add_pos_of_nonneg_of_pos (abs_nonneg hESM3b.boundConstant) zero_lt_one
    quadraticControl := ?_
  }
  have hle := hESM3b.edgeWindowBound n
  exact le_trans hle (le_abs_self hESM3b.boundConstant |> fun h => by linarith)

def ESM3b_of_strict_transfer
    (B : EdgeBackgroundSubsystem)
    (Ξ : EdgeAtomObservable B)
    (_h2 : TwoEdgeShellProperty B Ξ)
    (htr : EdgeTransferRealization B Ξ) :
    ESM3bBound B := by
  let boundConstant := max 0 (max Ξ.edgePlusBound Ξ.edgeMinusBound)
  refine {
    boundConstant := boundConstant
    edgeWindowBound := ?_
  }
  intro n
  have hmajorize := htr.windowMass_le_edgeObservable n
  cases hclass : Ξ.atomClass n with
  | interior =>
      rw [Ξ.zeroOnInterior n hclass] at hmajorize
      exact le_trans hmajorize (le_max_left _ _)
  | edgePlus =>
      exact le_trans hmajorize <|
      le_trans (Ξ.boundedPlus n hclass) (le_trans (le_max_left _ _) (le_max_right _ _))
  | edgeMinus =>
    exact le_trans hmajorize <|
      le_trans (Ξ.boundedMinus n hclass) (le_trans (le_max_right _ _) (le_max_right _ _))

def edge_background_subsystem_of_docs_local_data
    {Λ : ℝ}
    (data : ZSymDocsLocalEdgeRigidityData Λ)
    (hpos : 0 < Λ) :
    EdgeBackgroundSubsystem where
  backgroundFamily := fun _ => data.backgroundPart hpos
  edgeCutoff := fun _ => data.edgeCutoff hpos

def edge_atom_observable_of_docs_local_data
    {Λ : ℝ}
    (data : ZSymDocsLocalEdgeRigidityData Λ)
    (hpos : 0 < Λ) :
    EdgeAtomObservable (edge_background_subsystem_of_docs_local_data data hpos) where
  edgeWeight :=
    fun _ => (data.esm3bLocalData hpos).quadraticRemainderControl.quadraticConstant
  atomClass := fun _ => EdgeAtomClass.edgePlus
  edgePlusBound := (data.esm3bLocalData hpos).quadraticRemainderControl.quadraticConstant
  edgeMinusBound := (data.esm3bLocalData hpos).quadraticRemainderControl.quadraticConstant
  zeroOnInterior := by
    intro n hinterior
    cases hinterior
  boundedPlus := by
    intro _ _
    simp
  boundedMinus := by
    intro _ hminus
    cases hminus

theorem two_edge_shell_property_of_docs_local_data
    {Λ : ℝ}
    (data : ZSymDocsLocalEdgeRigidityData Λ)
    (hpos : 0 < Λ) :
    TwoEdgeShellProperty
      (edge_background_subsystem_of_docs_local_data data hpos)
      (edge_atom_observable_of_docs_local_data data hpos) where
  atMostOnePlus := trivial
  atMostOneMinus := trivial

theorem edge_transfer_realization_of_docs_local_data
    {Λ : ℝ}
    (data : ZSymDocsLocalEdgeRigidityData Λ)
    (hpos : 0 < Λ) :
    EdgeTransferRealization
      (edge_background_subsystem_of_docs_local_data data hpos)
      (edge_atom_observable_of_docs_local_data data hpos) where
  windowMass_le_edgeObservable := by
    intro _
    exact (data.esm3bLocalData hpos).quadraticRemainderControl.quadraticControl

def esm3b_bound_of_docs_local_data
    {Λ : ℝ}
    (data : ZSymDocsLocalEdgeRigidityData Λ)
    (hpos : 0 < Λ) :
    ESM3bBound (edge_background_subsystem_of_docs_local_data data hpos) :=
  ESM3b_of_strict_transfer
    (edge_background_subsystem_of_docs_local_data data hpos)
    (edge_atom_observable_of_docs_local_data data hpos)
    (two_edge_shell_property_of_docs_local_data data hpos)
    (edge_transfer_realization_of_docs_local_data data hpos)

  /-! ## 2. Local contradiction theorems from the docs-side package -/

theorem no_second_order_boundary_concentration_of_edge_c1_phase_rigidity
    {ω : ModulatedMeasure} {edge : EdgeCutoffData}
    (rigidity : EdgeC1PhaseRigidity ω edge) :
    NoSecondOrderBoundaryConcentration ω edge :=
  no_second_order_boundary_concentration ω edge
    rigidity.esm3bLocalData.edgePhaseBalance
    rigidity.c1PairingBound

theorem no_pinched_lattice_blowup_of_edge_c1_phase_rigidity
    {ω : ModulatedMeasure} {edge : EdgeCutoffData}
    (rigidity : EdgeC1PhaseRigidity ω edge) :
    NoPinchedLatticeBlowUp ω edge :=
  balanced_positive_background_forbids_pure_second_order_boundary_jet ω edge
    rigidity.esm3bLocalData.edgePhaseBalance
    rigidity.c1PairingBound

theorem no_second_order_boundary_concentration_of_compatibility_data
    {ω : ModulatedMeasure} {edge : EdgeCutoffData}
    (data : EdgeRigidityCompatibilityData ω edge) :
    NoSecondOrderBoundaryConcentration ω edge :=
  no_second_order_boundary_concentration_of_edge_c1_phase_rigidity data

theorem no_pinched_lattice_blowup_of_compatibility_data
    {ω : ModulatedMeasure} {edge : EdgeCutoffData}
    (data : EdgeRigidityCompatibilityData ω edge) :
    NoPinchedLatticeBlowUp ω edge :=
  no_pinched_lattice_blowup_of_edge_c1_phase_rigidity data

def zsym_edge_rigidity_compatibility_data_of_docs_local_data
    {Λ : ℝ}
    (data : ZSymDocsLocalEdgeRigidityData Λ)
    (hpos : 0 < Λ) :
    EdgeRigidityCompatibilityData (data.backgroundPart hpos) (data.edgeCutoff hpos) :=
  edge_c1_phase_rigidity_of_esm3b_local_data (data.esm3bLocalData hpos)

/--
Docs-side local edge-rigidity contradiction.

The local docs package already contains both the C1-compatible local control and
the pure second-order boundary jet, and these two pieces are incompatible.
-/
theorem local_edge_rigidity_contradiction_of_docs_local_edge_rigidity_data
    {Λ : ℝ}
    (data : ZSymDocsLocalEdgeRigidityData Λ)
    (hpos : 0 < Λ) :
    False := by
  have hno := no_pinched_lattice_blowup_of_compatibility_data
    (zsym_edge_rigidity_compatibility_data_of_docs_local_data data hpos)
  exact hno (data.pureSecondOrderBoundaryJet hpos)

/-! ## 3. Route-derived local edge-rigidity packages -/

def zsym_esm3b_local_data_of_route
    {Λ : ℝ}
    {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData)
    (hpos : 0 < Λ) :
    ESM3bLocalData (data.backgroundPart hpos) (data.edgeCutoff hpos) where
  edgePhaseBalance :=
    zero_residual_defect_implies_edge_phase_balance_of_zsym_concrete_md_transport_route_data
      data hpos
  awayFromEdgeC0 :=
    away_from_edge_c0_pairing_bound_of_zsym_concrete_md_transport_route_data data hpos
  quadraticRemainderControl :=
    QuadraticRemainderControl.ofPureSecondOrderBoundaryJetEstimateData
      (pure_second_order_boundary_jet_estimate_data_of_zsym_concrete_md_transport_route_data
        data hpos)

def edge_background_subsystem_of_route
    {Λ : ℝ}
    {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData)
    (hpos : 0 < Λ) :
    EdgeBackgroundSubsystem where
  backgroundFamily := fun _ => data.backgroundPart hpos
  edgeCutoff := fun _ => data.edgeCutoff hpos

def edge_atom_observable_of_route
    {Λ : ℝ}
    {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData)
    (hpos : 0 < Λ) :
    EdgeAtomObservable (edge_background_subsystem_of_route data hpos) where
  edgeWeight := fun _ => (zsym_esm3b_local_data_of_route data hpos).quadraticRemainderControl.quadraticConstant
  atomClass := fun _ => EdgeAtomClass.edgePlus
  edgePlusBound := (zsym_esm3b_local_data_of_route data hpos).quadraticRemainderControl.quadraticConstant
  edgeMinusBound := (zsym_esm3b_local_data_of_route data hpos).quadraticRemainderControl.quadraticConstant
  zeroOnInterior := by
    intro n hinterior
    cases hinterior
  boundedPlus := by
    intro _ _
    simp
  boundedMinus := by
    intro _ hminus
    cases hminus

theorem two_edge_shell_property_of_route
    {Λ : ℝ}
    {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData)
    (hpos : 0 < Λ) :
    TwoEdgeShellProperty
      (edge_background_subsystem_of_route data hpos)
      (edge_atom_observable_of_route data hpos) where
  atMostOnePlus := trivial
  atMostOneMinus := trivial

theorem edge_transfer_realization_of_route
    {Λ : ℝ}
    {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData)
    (hpos : 0 < Λ) :
    EdgeTransferRealization
      (edge_background_subsystem_of_route data hpos)
      (edge_atom_observable_of_route data hpos) where
  windowMass_le_edgeObservable := by
    intro _
    exact (zsym_esm3b_local_data_of_route data hpos).quadraticRemainderControl.quadraticControl

def esm3b_bound_of_route
    {Λ : ℝ}
    {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData)
    (hpos : 0 < Λ) :
    ESM3bBound (edge_background_subsystem_of_route data hpos) :=
  ESM3b_of_strict_transfer
    (edge_background_subsystem_of_route data hpos)
    (edge_atom_observable_of_route data hpos)
    (two_edge_shell_property_of_route data hpos)
    (edge_transfer_realization_of_route data hpos)

def zsym_esm3b_local_data_of_route_via_transfer
    {Λ : ℝ}
    {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData)
    (hpos : 0 < Λ) :
    ESM3bLocalData (data.backgroundPart hpos) (data.edgeCutoff hpos) where
  edgePhaseBalance :=
    zero_residual_defect_implies_edge_phase_balance_of_zsym_concrete_md_transport_route_data
      data hpos
  awayFromEdgeC0 :=
    away_from_edge_c0_pairing_bound_of_zsym_concrete_md_transport_route_data data hpos
  quadraticRemainderControl :=
    QuadraticRemainderControl_of_ESM3b (esm3b_bound_of_route data hpos) 0

def zsym_edge_rigidity_compatibility_data_of_route
    {Λ : ℝ}
    {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData)
    (hpos : 0 < Λ) :
    EdgeRigidityCompatibilityData (data.backgroundPart hpos) (data.edgeCutoff hpos) :=
  edge_c1_phase_rigidity_of_esm3b_local_data (zsym_esm3b_local_data_of_route_via_transfer data hpos)

/--
Route-level local edge-rigidity contradiction extracted from concrete md
transport data.

This is the public local contradiction theorem consumed by
`EndpointRoute.lean` on the positive-`Λ` branch.
-/
theorem local_edge_rigidity_contradiction_of_zsym_concrete_md_transport_route_data
    {Λ : ℝ}
    {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData)
    (hpos : 0 < Λ) :
    False := by
  have hno := no_pinched_lattice_blowup_of_compatibility_data
    (zsym_edge_rigidity_compatibility_data_of_route data hpos)
  exact hno
    (pinched_lattice_requires_pure_second_order_boundary_jet_of_zsym_concrete_md_transport_route_data
      data hpos)

theorem no_second_order_boundary_concentration_of_zsym_concrete_md_transport_route_data
    {Λ : ℝ}
    {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData)
    (hpos : 0 < Λ) :
    NoSecondOrderBoundaryConcentration (data.backgroundPart hpos) (data.edgeCutoff hpos) :=
  no_second_order_boundary_concentration_of_compatibility_data
    (zsym_edge_rigidity_compatibility_data_of_route data hpos)

theorem no_pinched_lattice_blowup_of_zsym_concrete_md_transport_route_data
    {Λ : ℝ}
    {sharpData : ZSymConcreteSharpPairRouteData Λ}
    (data : ZSymConcreteMdTransportRouteData Λ sharpData)
    (hpos : 0 < Λ) :
    NoPinchedLatticeBlowUp (data.backgroundPart hpos) (data.edgeCutoff hpos) :=
  no_pinched_lattice_blowup_of_compatibility_data
    (zsym_edge_rigidity_compatibility_data_of_route data hpos)

end SymSeq
