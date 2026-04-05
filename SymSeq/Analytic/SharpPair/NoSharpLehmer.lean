import SymSeq.Analytic.SharpPair.TailRigidity

/-!
# No-Sharp-Lehmer Reduction

This file packages the external `C8`-level exclusion input used in the
sharp-pair route. It turns tail rigidity into an exclusion statement, and then
bundles that exclusion with the `C6/C7` sharp-pair hypotheses.
-/

namespace SymSeq

 /--
 External `C8`-level exclusion input from the md argument: once tail rigidity is available
 for a sharp critical sequence, the sequence is excluded from the no-sharp-Lehmer route.
 This file treats the exclusion as an input surface, not as an internally derived theorem.
 -/
def NoSharpLehmerExclusion
    (seq : SharpCriticalSequence) (_profile : ArithmeticSideProfile seq) : Prop :=
  TailRigidityPrinciple seq → False

 /--
 Named package for the external `C8` exclusion input used by the sharp-pair reduction.
 Keeping this input in its own structure makes the remaining provenance obligation explicit.
 -/
 structure C8NoSharpLehmerInput where
   noSharpLehmerExclusion :
     ∀ (seq : SharpCriticalSequence) (_profile : ArithmeticSideProfile seq),
       NoSharpLehmerExclusion seq _profile

structure C6C7SharpPairHypotheses (Λ : ℝ) where
  c6_sharp_from_lambda_positive :
    0 < Λ → StrongLehmerData Λ
  midpoint_data_of_pair :
    ∀ pair : StrongLehmerData Λ, ExplicitMidpointDecomposition pair.seq
  midpoint_decay_of_pair :
    ∀ pair : StrongLehmerData Λ,
      MidpointAsymptotics ((midpoint_data_of_pair pair).toMidpointDecomposition)
  c7_tail_rigidity_from_obstruction :
    ∀ pair : StrongLehmerData Λ,
      ExplicitTailRigidityObstruction pair.seq → TailRigidityPrinciple pair.seq

structure C6C7ConcreteSharpPairHypotheses (Λ : ℝ)
    extends C6C7SharpPairHypotheses Λ where
  midpoint_terms_of_strong_pair :
    ∀ hpos : 0 < Λ,
      ExplicitMidpointDecomposition (c6_sharp_from_lambda_positive hpos).seq
  midpoint_decay_of_strong_pair :
    ∀ hpos : 0 < Λ,
      MidpointAsymptotics ((midpoint_terms_of_strong_pair hpos).toMidpointDecomposition)

structure C6C7C8ConcreteSharpPairHypotheses (Λ : ℝ)
    extends C6C7ConcreteSharpPairHypotheses Λ where
  c8_input : C8NoSharpLehmerInput

structure C6C7C8SharpPairHypotheses (Λ : ℝ) extends C6C7SharpPairHypotheses Λ where
  c8_input : C8NoSharpLehmerInput

 def C6C7C8ConcreteSharpPairHypotheses.c8_no_sharp_lehmer
     {Λ : ℝ} (hyp : C6C7C8ConcreteSharpPairHypotheses Λ) :
     ∀ (seq : SharpCriticalSequence) (_profile : ArithmeticSideProfile seq),
       NoSharpLehmerExclusion seq _profile :=
   hyp.c8_input.noSharpLehmerExclusion

 def C6C7C8SharpPairHypotheses.c8_no_sharp_lehmer
     {Λ : ℝ} (hyp : C6C7C8SharpPairHypotheses Λ) :
     ∀ (seq : SharpCriticalSequence) (_profile : ArithmeticSideProfile seq),
       NoSharpLehmerExclusion seq _profile :=
   hyp.c8_input.noSharpLehmerExclusion

def C6C7C8ConcreteSharpPairHypotheses.toC6C7C8SharpPairHypotheses
    {Λ : ℝ}
    (hyp : C6C7C8ConcreteSharpPairHypotheses Λ) :
    C6C7C8SharpPairHypotheses Λ where
  toC6C7SharpPairHypotheses := hyp.toC6C7ConcreteSharpPairHypotheses.toC6C7SharpPairHypotheses
  c8_input := hyp.c8_input

structure SharpPairReductionContext extends RHReductionContext where
  sharp_from_lambda_positive :
    0 < lambda_seqq → StrongLehmerData lambda_seqq
  midpoint_data :
    ∀ pair : StrongLehmerData lambda_seqq, ExplicitMidpointDecomposition pair.seq
  midpoint_asymptotics :
    ∀ pair : StrongLehmerData lambda_seqq,
      MidpointAsymptotics ((midpoint_data pair).toMidpointDecomposition)
  tail_rigidity_from_obstruction :
    ∀ pair : StrongLehmerData lambda_seqq,
      ExplicitTailRigidityObstruction pair.seq → TailRigidityPrinciple pair.seq

def SharpPairReductionContext.ofC6C7
    (ctx : RHReductionContext)
    (hyp : C6C7SharpPairHypotheses ctx.lambda_seqq) :
    SharpPairReductionContext where
  toRHReductionContext := ctx
  sharp_from_lambda_positive := hyp.c6_sharp_from_lambda_positive
  midpoint_data := hyp.midpoint_data_of_pair
  midpoint_asymptotics := hyp.midpoint_decay_of_pair
  tail_rigidity_from_obstruction := hyp.c7_tail_rigidity_from_obstruction

def SharpPairReductionContext.ofConcreteC6C7
    (ctx : RHReductionContext)
    (hyp : C6C7ConcreteSharpPairHypotheses ctx.lambda_seqq) :
    SharpPairReductionContext :=
  SharpPairReductionContext.ofC6C7 ctx hyp.toC6C7SharpPairHypotheses

def Lambda_positive_implies_sharp_critical_pairs_of_C6
    (ctx : RHReductionContext)
    (hyp : C6C7SharpPairHypotheses ctx.lambda_seqq)
    (hpos : 0 < ctx.lambda_seqq) :
    StrongLehmerData ctx.lambda_seqq :=
  hyp.c6_sharp_from_lambda_positive hpos

def Lambda_positive_implies_sharp_pair_data_of_C6
    (ctx : RHReductionContext)
    (hyp : C6C7SharpPairHypotheses ctx.lambda_seqq)
    (hpos : 0 < ctx.lambda_seqq) :
    SharpCriticalPairData ctx.lambda_seqq :=
  (Lambda_positive_implies_sharp_critical_pairs_of_C6 ctx hyp hpos).toSharpCriticalPairData

def sharp_pairs_imply_tail_rigidity_obstruction_of_C7
    {Λ : ℝ}
    (hyp : C6C7SharpPairHypotheses Λ)
    (pair : StrongLehmerData Λ) :
    ExplicitTailRigidityObstruction pair.seq where
  midpointData := hyp.midpoint_data_of_pair pair
  midpointAsymptotics := hyp.midpoint_decay_of_pair pair

def Lambda_positive_implies_sharp_critical_pairs (ctx : SharpPairReductionContext)
    (hpos : 0 < ctx.lambda_seqq) :
  StrongLehmerData ctx.lambda_seqq :=
  ctx.sharp_from_lambda_positive hpos

def Lambda_positive_implies_strong_lehmer_data
    {Λ : ℝ}
    (hyp : C6C7ConcreteSharpPairHypotheses Λ)
    (hpos : 0 < Λ) :
    StrongLehmerData Λ :=
  hyp.c6_sharp_from_lambda_positive hpos

def explicit_midpoint_decomposition_of_concrete_C6
    {Λ : ℝ}
    (hyp : C6C7ConcreteSharpPairHypotheses Λ)
    (hpos : 0 < Λ) :
    ExplicitMidpointDecomposition (Lambda_positive_implies_strong_lehmer_data hyp hpos).seq :=
  hyp.midpoint_terms_of_strong_pair hpos

theorem explicit_midpoint_asymptotics_of_concrete_C6
    {Λ : ℝ}
    (hyp : C6C7ConcreteSharpPairHypotheses Λ)
    (hpos : 0 < Λ) :
    MidpointAsymptotics
      ((explicit_midpoint_decomposition_of_concrete_C6 hyp hpos).toMidpointDecomposition) :=
  hyp.midpoint_decay_of_strong_pair hpos

def explicit_tail_obstruction_of_concrete_C6
    {Λ : ℝ}
    (hyp : C6C7ConcreteSharpPairHypotheses Λ)
    (hpos : 0 < Λ) :
    ExplicitTailRigidityObstruction (Lambda_positive_implies_strong_lehmer_data hyp hpos).seq where
  midpointData := explicit_midpoint_decomposition_of_concrete_C6 hyp hpos
  midpointAsymptotics := explicit_midpoint_asymptotics_of_concrete_C6 hyp hpos

theorem tail_rigidity_of_concrete_C6C7
    {Λ : ℝ}
    (hyp : C6C7ConcreteSharpPairHypotheses Λ)
    (hpos : 0 < Λ) :
    TailRigidityPrinciple (Lambda_positive_implies_strong_lehmer_data hyp hpos).seq := by
  let pair := Lambda_positive_implies_strong_lehmer_data hyp hpos
  exact hyp.c7_tail_rigidity_from_obstruction pair
    (explicit_tail_obstruction_of_concrete_C6 hyp hpos)

theorem no_sharp_lehmer (_ctx : SharpPairReductionContext)
    (hno : ∀ (seq : SharpCriticalSequence) (_profile : ArithmeticSideProfile seq),
      NoSharpLehmerExclusion seq _profile)
    (seq : SharpCriticalSequence) (_profile : ArithmeticSideProfile seq)
    (htail : TailRigidityPrinciple seq) : False :=
  hno seq _profile htail

theorem no_sharp_lehmer_of_C8
    {Λ : ℝ}
    (hyp : C6C7C8SharpPairHypotheses Λ)
    (seq : SharpCriticalSequence)
    (_profile : ArithmeticSideProfile seq)
    (htail : TailRigidityPrinciple seq) : False :=
  hyp.c8_no_sharp_lehmer seq _profile htail

theorem no_sharp_lehmer_reduction
    {Λ : ℝ}
    (hΛ_nonneg : 0 <= Λ)
    (hyp : C6C7SharpPairHypotheses Λ)
    (hno : ∀ (seq : SharpCriticalSequence) (_profile : ArithmeticSideProfile seq),
      NoSharpLehmerExclusion seq _profile) :
    Λ = 0 := by
  have hnotpos : ¬ 0 < Λ := by
    intro hpos
    let pair := hyp.c6_sharp_from_lambda_positive hpos
    have hobstruction : ExplicitTailRigidityObstruction pair.seq :=
      sharp_pairs_imply_tail_rigidity_obstruction_of_C7
        hyp
        pair
    have htail : TailRigidityPrinciple pair.seq :=
      hyp.c7_tail_rigidity_from_obstruction pair hobstruction
    exact hno pair.seq pair.profile htail
  exact le_antisymm (le_of_not_gt hnotpos) hΛ_nonneg

theorem no_sharp_lehmer_reduction_of_context (ctx : SharpPairReductionContext)
    (hno : ∀ (seq : SharpCriticalSequence) (_profile : ArithmeticSideProfile seq),
      NoSharpLehmerExclusion seq _profile) :
    ctx.lambda_seqq = 0 :=
  no_sharp_lehmer_reduction ctx.lambda_nonneg
    {
      c6_sharp_from_lambda_positive := ctx.sharp_from_lambda_positive
      midpoint_data_of_pair := ctx.midpoint_data
      midpoint_decay_of_pair := ctx.midpoint_asymptotics
      c7_tail_rigidity_from_obstruction := ctx.tail_rigidity_from_obstruction
    }
    hno

theorem no_sharp_lehmer_reduction_of_C6C7C8
    (ctx : RHReductionContext)
    (hyp : C6C7SharpPairHypotheses ctx.lambda_seqq)
    (hno : ∀ (seq : SharpCriticalSequence) (_profile : ArithmeticSideProfile seq),
      NoSharpLehmerExclusion seq _profile) :
    ctx.lambda_seqq = 0 :=
  no_sharp_lehmer_reduction ctx.lambda_nonneg hyp hno

theorem no_sharp_lehmer_reduction_of_explicit_C6C7C8
    (ctx : RHReductionContext)
    (hyp : C6C7C8SharpPairHypotheses ctx.lambda_seqq) :
    ctx.lambda_seqq = 0 :=
  no_sharp_lehmer_reduction_of_C6C7C8 ctx hyp.toC6C7SharpPairHypotheses hyp.c8_no_sharp_lehmer

theorem no_sharp_lehmer_reduction_of_concrete_C6C7C8
    (ctx : RHReductionContext)
    (hyp : C6C7C8ConcreteSharpPairHypotheses ctx.lambda_seqq) :
    ctx.lambda_seqq = 0 :=
  no_sharp_lehmer_reduction
    ctx.lambda_nonneg
    hyp.toC6C7ConcreteSharpPairHypotheses.toC6C7SharpPairHypotheses
    hyp.c8_no_sharp_lehmer

/--
The exact conditional final node isolated in `Fix_297_Last_Gap.md`: once tail rigidity and the
external no-sharp-Lehmer exclusion are available on the sharp branch, positive `Λ` is impossible.
-/
theorem tail_rigidity_and_no_sharp_lehmer
    {Λ : ℝ}
    (hΛ_nonneg : 0 <= Λ)
    (hyp : C6C7C8SharpPairHypotheses Λ) :
    Λ = 0 :=
  no_sharp_lehmer_reduction hΛ_nonneg hyp.toC6C7SharpPairHypotheses hyp.c8_no_sharp_lehmer

theorem tail_rigidity_and_no_sharp_lehmer_of_context
    (ctx : RHReductionContext)
    (hyp : C6C7C8SharpPairHypotheses ctx.lambda_seqq) :
    ctx.lambda_seqq = 0 :=
  tail_rigidity_and_no_sharp_lehmer ctx.lambda_nonneg hyp

theorem tail_rigidity_and_no_sharp_lehmer_of_concrete_context
    (ctx : RHReductionContext)
    (hyp : C6C7C8ConcreteSharpPairHypotheses ctx.lambda_seqq) :
    ctx.lambda_seqq = 0 :=
  no_sharp_lehmer_reduction_of_concrete_C6C7C8 ctx hyp

theorem riemann_hypothesis_of_tail_rigidity_and_no_sharp_lehmer
    (ctx : RHReductionContext)
    (hyp : C6C7C8SharpPairHypotheses ctx.lambda_seqq) :
    RiemannHypothesis :=
  ctx.rh_characterization.2 (tail_rigidity_and_no_sharp_lehmer_of_context ctx hyp)

theorem riemann_hypothesis_of_tail_rigidity_and_no_sharp_lehmer_of_concrete_context
    (ctx : RHReductionContext)
    (hyp : C6C7C8ConcreteSharpPairHypotheses ctx.lambda_seqq) :
    RiemannHypothesis :=
  ctx.rh_characterization.2 (tail_rigidity_and_no_sharp_lehmer_of_concrete_context ctx hyp)

end SymSeq
