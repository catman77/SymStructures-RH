import SymSeq.Analytic.SharpPair.Midpoint

/-!
# Sharp-Pair Tail Rigidity

This file packages the tail-rigidity obstruction and the principle that the
residual tail contribution vanishes. In the RH route, this is the mechanism
that collapses the remaining obstruction to a pure tail statement.
-/

namespace SymSeq

structure ExplicitTailRigidityObstruction (seq : SharpCriticalSequence) where
  midpointData : ExplicitMidpointDecomposition seq
  midpointAsymptotics : MidpointAsymptotics midpointData.toMidpointDecomposition

def TailRigidityObstruction (seq : SharpCriticalSequence) : Prop :=
  Nonempty (ExplicitTailRigidityObstruction seq)

noncomputable def tail_rigidity_integral (seq : SharpCriticalSequence) (n : ℕ) (cutoff : ℝ) : ℝ :=
  tail_defect seq cutoff n

def TailRigidityPrinciple (seq : SharpCriticalSequence) : Prop :=
  ∀ cutoff : ℝ, ∀ n : ℕ, tail_rigidity_integral seq n cutoff = 0

abbrev ZeroResidualDefect (seq : SharpCriticalSequence) : Prop :=
  TailRigidityPrinciple seq

def remaining_obstruction_is_pure_tail {seq : SharpCriticalSequence}
    (data : ExplicitMidpointDecomposition seq)
    (hasymp : MidpointAsymptotics data.toMidpointDecomposition) :
    ExplicitTailRigidityObstruction seq where
  midpointData := data
  midpointAsymptotics := hasymp

theorem sharp_pairs_imply_tail_rigidity_obstruction {seq : SharpCriticalSequence}
    (data : ExplicitMidpointDecomposition seq)
    (hasymp : MidpointAsymptotics data.toMidpointDecomposition) :
    TailRigidityObstruction seq := by
  exact ⟨remaining_obstruction_is_pure_tail data hasymp⟩

theorem explicit_tail_obstruction_is_tail_obstruction {seq : SharpCriticalSequence}
    (data : ExplicitTailRigidityObstruction seq) :
    TailRigidityObstruction seq :=
  ⟨data⟩

theorem zero_residual_defect_implies_tail_rigidity {seq : SharpCriticalSequence}
    (hzero : ZeroResidualDefect seq) :
    TailRigidityPrinciple seq :=
  hzero

theorem zero_residual_defect_kills_tail_rigidity_integral {seq : SharpCriticalSequence}
    (hzero : ZeroResidualDefect seq)
    (cutoff : ℝ)
    (n : ℕ) :
    tail_rigidity_integral seq n cutoff = 0 :=
  hzero cutoff n

theorem zero_residual_defect_kills_tail_defect {seq : SharpCriticalSequence}
    (hzero : ZeroResidualDefect seq)
    (cutoff : ℝ)
    (n : ℕ) :
    tail_defect seq cutoff n = 0 :=
  hzero cutoff n

theorem tail_rigidity_implies_no_residual_midpoint_defect {seq : SharpCriticalSequence}
    (htr : TailRigidityPrinciple seq)
  (_hmid : TailRigidityObstruction seq) :
    ∀ ε > 0, ∃ cutoff : ℝ, ∀ n, |tail_rigidity_integral seq n cutoff| <= ε :=
by
  intro ε hε
  refine ⟨0, ?_⟩
  intro n
  rw [htr 0 n]
  simpa using hε.le

end SymSeq
