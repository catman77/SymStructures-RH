import SymSeq.Analytic.Barrier.Assembly

/-!
# Barrier Consequences

This file extracts contradiction theorems from the assembled barrier exclusion
data. It is the short consequence layer that turns rigidity hypotheses into
explicit impossibility statements for sharp critical sequences.
-/

namespace SymSeq

/-! ## 1. Contradiction wrappers for pinched-lattice exclusion -/

/--
The core contradiction exported by the exclusion layer.

Given a pinched-exclusion package, any sharp critical sequence equipped with its
arithmetic profile and tail rigidity data is impossible.
-/
theorem pinched_exclusion_contradiction (pinched : EdgeBarrierPinchedExclusionData)
    (seq : SharpCriticalSequence) (profile : ArithmeticSideProfile seq)
    (htail : TailRigidityPrinciple seq) : False :=
  pinched.no_pinched_lattice seq profile htail

/--
Convenience wrapper that first upgrades raw exclusion data to the pinched form
and then applies `pinched_exclusion_contradiction`.
-/
theorem pinched_exclusion_contradiction_of_exclusion_data
    (exclusionData : EdgeBarrierExclusionData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (htail : TailRigidityPrinciple seq) : False :=
  pinched_exclusion_contradiction
    (EdgeBarrierPinchedExclusionData.ofExclusionData exclusionData)
    seq profile htail

theorem pinched_exclusion_contradiction_of_background_rigidity_data
    (transportData : FourierEdgeBackgroundRigidityAssumptions)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (htail : TailRigidityPrinciple seq) : False :=
  pinched_exclusion_contradiction
    (EdgeBarrierPinchedExclusionData.ofBackgroundRigidityData transportData)
    seq profile htail

theorem pinched_exclusion_contradiction_of_background_rigidity_witness_data
    (transportData : FourierEdgeBackgroundRigidityWitnessAssumptions)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (htail : TailRigidityPrinciple seq) : False :=
  pinched_exclusion_contradiction
    (EdgeBarrierPinchedExclusionData.ofBackgroundRigidityWitnessData transportData)
    seq profile htail

/--
Program-data version of the contradiction theorem used by the RH-facing route.
-/
theorem pinched_exclusion_contradiction_of_background_rigidity_program_data
    (transportData : FourierEdgeBackgroundRigidityProgramData)
    (seq : SharpCriticalSequence)
    (profile : ArithmeticSideProfile seq)
    (htail : TailRigidityPrinciple seq) : False :=
  pinched_exclusion_contradiction
    (EdgeBarrierPinchedExclusionData.ofBackgroundRigidityProgramData transportData)
    seq profile htail

end SymSeq
