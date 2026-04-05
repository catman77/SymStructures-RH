import SymSeq.Analytic.SharpPair.Basic

/-!
# Sharp-Pair Midpoint Decomposition

This file defines the midpoint functional and splits it into local, mesoscopic,
and tail contributions. It is the first quantitative layer in the sharp-pair
analysis.
-/

namespace SymSeq

open Filter

noncomputable def midpoint_functional (seq : SharpCriticalSequence) (n : ℕ) : ℝ :=
  seq.sigma n

noncomputable def tail_defect (seq : SharpCriticalSequence) (cutoff : ℝ) (n : ℕ) : ℝ :=
  oneSidedCountingDifference seq n cutoff / (cutoff + 1 / 2) ^ 2

structure ExplicitMidpointDecomposition (seq : SharpCriticalSequence) where
  cutoff : ℝ
  localWindowContribution : ℕ → ℝ
  mesoscopicContribution : ℕ → ℝ
  residualTailContribution : ℕ → ℝ
  residualTail_is_tail_defect :
    ∀ n, residualTailContribution n = tail_defect seq cutoff n
  midpoint_split : ∀ n,
    midpoint_functional seq n =
      localWindowContribution n + mesoscopicContribution n + residualTailContribution n

abbrev MidpointDecomposition (seq : SharpCriticalSequence) :=
  ExplicitMidpointDecomposition seq

namespace MidpointDecomposition

def localPart {seq : SharpCriticalSequence} (data : MidpointDecomposition seq) : ℕ → ℝ :=
  data.localWindowContribution

def mesoscopicDefect {seq : SharpCriticalSequence} (data : MidpointDecomposition seq) : ℕ → ℝ :=
  data.mesoscopicContribution

def tailPart {seq : SharpCriticalSequence} (data : MidpointDecomposition seq) : ℕ → ℝ :=
  data.residualTailContribution

theorem tailRepresentation {seq : SharpCriticalSequence} (data : MidpointDecomposition seq) :
    ∀ n, data.tailPart n = tail_defect seq data.cutoff n :=
  data.residualTail_is_tail_defect

theorem decomposition {seq : SharpCriticalSequence} (data : MidpointDecomposition seq) :
    ∀ n,
      midpoint_functional seq n = data.localPart n + data.mesoscopicDefect n + data.tailPart n :=
  data.midpoint_split

end MidpointDecomposition

structure MidpointAsymptotics {seq : SharpCriticalSequence}
    (data : MidpointDecomposition seq) : Prop where
  local_tendsto_zero : Tendsto data.localPart atTop (nhds 0)
  mesoscopic_tendsto_zero : Tendsto data.mesoscopicDefect atTop (nhds 0)

def ExplicitMidpointDecomposition.toMidpointDecomposition
    {seq : SharpCriticalSequence}
    (data : ExplicitMidpointDecomposition seq) :
    MidpointDecomposition seq :=
  data

theorem midpoint_functional_decomposition {seq : SharpCriticalSequence}
    (data : MidpointDecomposition seq) :
    ∀ n,
      midpoint_functional seq n = data.localPart n + data.mesoscopicDefect n + data.tailPart n :=
  data.decomposition

theorem fixed_scale_profile_becomes_arithmetic {seq : SharpCriticalSequence}
    (profile : ArithmeticSideProfile seq) :
    ∃ step : ℝ,
      (∀ n m, profile.leftProfile n (m + 1) - profile.leftProfile n m = step) ∧
      (∀ n m, profile.rightProfile n (m + 1) - profile.rightProfile n m = step) := by
  exact ⟨profile.referenceStep, profile.leftArithmetic, profile.rightArithmetic⟩

theorem midpoint_tail_part_is_explicit_defect {seq : SharpCriticalSequence}
    (data : MidpointDecomposition seq) :
    ∀ n, data.tailPart n = tail_defect seq data.cutoff n :=
  data.tailRepresentation

theorem explicit_midpoint_tail_part_is_explicit_defect {seq : SharpCriticalSequence}
    (data : ExplicitMidpointDecomposition seq) :
    ∀ n,
      data.toMidpointDecomposition.tailPart n =
        tail_defect seq data.toMidpointDecomposition.cutoff n :=
  data.residualTail_is_tail_defect

theorem explicit_midpoint_functional_decomposition {seq : SharpCriticalSequence}
    (data : ExplicitMidpointDecomposition seq) :
    ∀ n,
      midpoint_functional seq n =
        data.toMidpointDecomposition.localPart n +
          data.toMidpointDecomposition.mesoscopicDefect n +
          data.toMidpointDecomposition.tailPart n :=
  data.midpoint_split

theorem local_midpoint_part_vanishes {seq : SharpCriticalSequence}
    (data : MidpointDecomposition seq)
    (hasymp : MidpointAsymptotics data) :
    Tendsto data.localPart atTop (nhds 0) :=
  hasymp.local_tendsto_zero

theorem mesoscopic_defect_vanishes {seq : SharpCriticalSequence}
    (data : MidpointDecomposition seq)
    (hasymp : MidpointAsymptotics data) :
    Tendsto data.mesoscopicDefect atTop (nhds 0) :=
  hasymp.mesoscopic_tendsto_zero

theorem midpoint_asymptotics_of_pointwise_zero {seq : SharpCriticalSequence}
    (data : MidpointDecomposition seq)
    (hlocal : ∀ n, data.localPart n = 0)
    (hmeso : ∀ n, data.mesoscopicDefect n = 0) :
    MidpointAsymptotics data where
  local_tendsto_zero := by
     exact (tendsto_congr (fun n => hlocal n)).2 tendsto_const_nhds
  mesoscopic_tendsto_zero := by
     exact (tendsto_congr (fun n => hmeso n)).2 tendsto_const_nhds

theorem explicit_midpoint_asymptotics_of_pointwise_zero {seq : SharpCriticalSequence}
    (data : ExplicitMidpointDecomposition seq)
    (hlocal : ∀ n, data.localWindowContribution n = 0)
    (hmeso : ∀ n, data.mesoscopicContribution n = 0) :
    MidpointAsymptotics data.toMidpointDecomposition :=
  midpoint_asymptotics_of_pointwise_zero data.toMidpointDecomposition hlocal hmeso

end SymSeq
