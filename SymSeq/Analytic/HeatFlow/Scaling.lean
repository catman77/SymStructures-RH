import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import SymSeq.Analytic.HeatFlow.Base

/-!
# Heat-Flow Scaling and Endpoint Data

This file defines the concrete lambda packages used to state RH as an endpoint
condition `Λ_SEq = 0`. It is the data-layer interface between heat-flow objects
and theorem-level RH characterizations.
-/

namespace SymSeq

structure ConcreteRiemannHypothesisReductionData extends ConcreteHeatFlowRealization where
  lambda_seqq : ℝ
  lambda_nonneg : 0 <= lambda_seqq
  rh_characterization : RiemannHypothesis ↔ lambda_seqq = 0

structure ConcreteLambdaSeqqValueData where
  lambda_seqq : ℝ
  lambda_nonneg : 0 <= lambda_seqq

structure ConcreteLambdaSeqqData extends ConcreteLambdaSeqqValueData

def ConcreteLambdaSeqqData.toValueData
    (data : ConcreteLambdaSeqqData) :
    ConcreteLambdaSeqqValueData where
  lambda_seqq := data.lambda_seqq
  lambda_nonneg := data.lambda_nonneg

structure ConcreteLambdaSeqqTheoryData (data : ConcreteLambdaSeqqValueData) where
  rh_iff_lambda_seqq_eq_zero : RiemannHypothesis ↔ data.lambda_seqq = 0

def ConcreteLambdaSeqqTheoryData.ofConcreteLambdaSeqqData
    (data : ConcreteLambdaSeqqData)
    (theory : ConcreteLambdaSeqqTheoryData data.toValueData) :
    ConcreteLambdaSeqqTheoryData data.toValueData :=
  theory

def ConcreteLambdaSeqqData.zero :
    ConcreteLambdaSeqqData where
  lambda_seqq := 0
  lambda_nonneg := le_rfl

def ConcreteLambdaSeqqTheoryData.zeroOfRiemannHypothesis
    (hRh : RiemannHypothesis) :
    ConcreteLambdaSeqqTheoryData ConcreteLambdaSeqqData.zero.toValueData where
  rh_iff_lambda_seqq_eq_zero := by
    constructor
    · intro _
      rfl
    · intro _
      exact hRh

structure ZSymConcreteLambdaValueData where
  lambda_seqq : ℝ
  lambda_nonneg : 0 <= lambda_seqq

def ConcreteLambdaSeqqValueData.toZSymConcreteLambdaValueData
    (data : ConcreteLambdaSeqqValueData) :
    ZSymConcreteLambdaValueData where
  lambda_seqq := data.lambda_seqq
  lambda_nonneg := data.lambda_nonneg

structure ZSymConcreteHeatReductionData extends ConcreteHeatFlowRealization where
  lambdaData : ZSymConcreteLambdaValueData

structure ZSymConcreteHeatTheoryData (data : ZSymConcreteHeatReductionData) where
  rh_iff_lambda_seqq_eq_zero : RiemannHypothesis ↔ data.lambdaData.lambda_seqq = 0

def ZSymConcreteHeatReductionData.ofLambdaValueData
    (data : ZSymConcreteLambdaValueData) :
    ZSymConcreteHeatReductionData where
  toConcreteHeatFlowRealization := zsym_concrete_heat_flow_realization
  lambdaData := data

def ConcreteLambdaSeqqValueData.toZSymConcreteHeatReductionData
    (data : ConcreteLambdaSeqqValueData) :
    ZSymConcreteHeatReductionData :=
  ZSymConcreteHeatReductionData.ofLambdaValueData data.toZSymConcreteLambdaValueData

structure ZSymLambdaReductionWitness (data : ZSymConcreteHeatReductionData) where
  rh_iff_lambda_seqq_eq_zero :
    RiemannHypothesis ↔ data.lambdaData.lambda_seqq = 0

def ZSymConcreteHeatTheoryData.ofLambdaReductionWitness
    {data : ZSymConcreteHeatReductionData}
    (witness : ZSymLambdaReductionWitness data) :
    ZSymConcreteHeatTheoryData data where
  rh_iff_lambda_seqq_eq_zero := witness.rh_iff_lambda_seqq_eq_zero

structure ZSymNewmanScalingData extends ZSymConcreteHeatReductionData where
  lambdaDN : ℝ
  lambda_seqq_eq_lambdaDN_quarter : lambdaData.lambda_seqq = lambdaDN / 4

structure ZSymNewmanRHWitness (data : ZSymNewmanScalingData) where
  rh_iff_lambdaDN_eq_zero : RiemannHypothesis ↔ data.lambdaDN = 0

def ZSymNewmanScalingData.ofValueData
    (data : ConcreteLambdaSeqqValueData) :
    ZSymNewmanScalingData where
  toZSymConcreteHeatReductionData := data.toZSymConcreteHeatReductionData
  lambdaDN := 4 * data.lambda_seqq
  lambda_seqq_eq_lambdaDN_quarter := by
    change data.lambda_seqq = (4 * data.lambda_seqq) / 4
    field_simp

def ZSymNewmanScalingData.ofConcreteLambdaSeqqData
    (data : ConcreteLambdaSeqqData) :
    ZSymNewmanScalingData where
  toZSymConcreteHeatReductionData := {
    toConcreteHeatFlowRealization := zsym_concrete_heat_flow_realization
    lambdaData := {
      lambda_seqq := data.lambda_seqq
      lambda_nonneg := data.lambda_nonneg
    }
  }
  lambdaDN := 4 * data.lambda_seqq
  lambda_seqq_eq_lambdaDN_quarter := by
    field_simp

def ZSymNewmanRHWitness.ofConcreteLambdaSeqqData
    (data : ConcreteLambdaSeqqData)
    (theory : ConcreteLambdaSeqqTheoryData data.toValueData) :
    ZSymNewmanRHWitness (ZSymNewmanScalingData.ofConcreteLambdaSeqqData data) where
  rh_iff_lambdaDN_eq_zero := by
    constructor
    · intro hRh
      have hseqq : data.lambda_seqq = 0 := theory.rh_iff_lambda_seqq_eq_zero.1 hRh
      simp [ZSymNewmanScalingData.ofConcreteLambdaSeqqData, hseqq]
    · intro hdn
      have hseqq : data.lambda_seqq = 0 := by
        have hscaled : 4 * data.lambda_seqq = 0 := by
          simpa [ZSymNewmanScalingData.ofConcreteLambdaSeqqData] using hdn
        linarith
      exact theory.rh_iff_lambda_seqq_eq_zero.2 hseqq

theorem lambdaDN_eq_zero_iff_lambdaSEq_eq_zero
    (data : ZSymNewmanScalingData) :
    data.lambdaDN = 0 ↔ data.lambdaData.lambda_seqq = 0 := by
  constructor
  · intro hzero
    rw [data.lambda_seqq_eq_lambdaDN_quarter, hzero]
    norm_num
  · intro hzero
    rw [data.lambda_seqq_eq_lambdaDN_quarter] at hzero
    linarith

def ZSymConcreteHeatTheoryData.ofNewmanRHWitness
    {data : ZSymNewmanScalingData}
    (witness : ZSymNewmanRHWitness data) :
    ZSymConcreteHeatTheoryData data.toZSymConcreteHeatReductionData where
  rh_iff_lambda_seqq_eq_zero := by
    constructor
    · intro hRh
      have hdn : data.lambdaDN = 0 := (witness.rh_iff_lambdaDN_eq_zero).1 hRh
      exact (lambdaDN_eq_zero_iff_lambdaSEq_eq_zero data).1 hdn
    · intro hseqq
      have hdn : data.lambdaDN = 0 := (lambdaDN_eq_zero_iff_lambdaSEq_eq_zero data).2 hseqq
      exact (witness.rh_iff_lambdaDN_eq_zero).2 hdn

def ZSymNewmanRHWitness.toLambdaReductionWitness
    {data : ZSymNewmanScalingData}
    (witness : ZSymNewmanRHWitness data) :
    ZSymLambdaReductionWitness data.toZSymConcreteHeatReductionData where
  rh_iff_lambda_seqq_eq_zero := by
    constructor
    · intro hRh
      have hdn : data.lambdaDN = 0 := (witness.rh_iff_lambdaDN_eq_zero).1 hRh
      exact (lambdaDN_eq_zero_iff_lambdaSEq_eq_zero data).1 hdn
    · intro hseqq
      have hdn : data.lambdaDN = 0 := (lambdaDN_eq_zero_iff_lambdaSEq_eq_zero data).2 hseqq
      exact (witness.rh_iff_lambdaDN_eq_zero).2 hdn

def ZSymLambdaReductionWitness.toConcreteLambdaSeqqData
    {data : ZSymConcreteHeatReductionData}
  (_witness : ZSymLambdaReductionWitness data) :
    ConcreteLambdaSeqqData where
  lambda_seqq := data.lambdaData.lambda_seqq
  lambda_nonneg := data.lambdaData.lambda_nonneg

def ZSymLambdaReductionWitness.toConcreteLambdaSeqqTheoryData
    {data : ZSymConcreteHeatReductionData}
    (witness : ZSymLambdaReductionWitness data) :
    ConcreteLambdaSeqqTheoryData (witness.toConcreteLambdaSeqqData.toValueData) where
  rh_iff_lambda_seqq_eq_zero := witness.rh_iff_lambda_seqq_eq_zero

def ZSymLambdaReductionWitness.toConcreteReductionData
    {data : ZSymConcreteHeatReductionData}
    (witness : ZSymLambdaReductionWitness data) :
    ConcreteRiemannHypothesisReductionData where
  toConcreteHeatFlowRealization := data.toConcreteHeatFlowRealization
  lambda_seqq := data.lambdaData.lambda_seqq
  lambda_nonneg := data.lambdaData.lambda_nonneg
  rh_characterization := witness.rh_iff_lambda_seqq_eq_zero

def zsymConcreteHeatReductionDataOfConcreteLambdaSeqqData
    (data : ConcreteLambdaSeqqData) :
    ZSymConcreteHeatReductionData :=
  ZSymConcreteHeatReductionData.ofLambdaValueData {
    lambda_seqq := data.lambda_seqq
    lambda_nonneg := data.lambda_nonneg
  }

def zsymConcreteHeatTheoryDataOfConcreteLambdaSeqqData
    (data : ConcreteLambdaSeqqData)
    (theory : ConcreteLambdaSeqqTheoryData data.toValueData) :
    ZSymConcreteHeatTheoryData (zsymConcreteHeatReductionDataOfConcreteLambdaSeqqData data) where
  rh_iff_lambda_seqq_eq_zero := theory.rh_iff_lambda_seqq_eq_zero

def zsymLambdaReductionWitnessOfConcreteLambdaSeqqData
    (data : ConcreteLambdaSeqqData)
    (theory : ConcreteLambdaSeqqTheoryData data.toValueData) :
    ZSymLambdaReductionWitness
      (zsymConcreteHeatReductionDataOfConcreteLambdaSeqqData data) where
  rh_iff_lambda_seqq_eq_zero :=
    (zsymConcreteHeatTheoryDataOfConcreteLambdaSeqqData data theory).rh_iff_lambda_seqq_eq_zero

def ConcreteRiemannHypothesisReductionData.ofZSymLambdaData
    (data : ConcreteLambdaSeqqData)
    (theory : ConcreteLambdaSeqqTheoryData data.toValueData) :
    ConcreteRiemannHypothesisReductionData where
  toConcreteHeatFlowRealization := zsym_concrete_heat_flow_realization
  lambda_seqq := data.lambda_seqq
  lambda_nonneg := data.lambda_nonneg
  rh_characterization := theory.rh_iff_lambda_seqq_eq_zero

structure RHReductionContext extends HeatFlowModel where
  lambda_nonneg : 0 <= lambda_seqq
  rh_characterization : RiemannHypothesis ↔ lambda_seqq = 0

def RHReductionContext.ofConcreteReductionData
    (data : ConcreteRiemannHypothesisReductionData) :
    RHReductionContext where
  lambda_seqq := data.lambda_seqq
  lambda_nonneg := data.lambda_nonneg
  rh_characterization := data.rh_characterization

theorem rh_iff_lambda_seqq_eq_zero_of_concrete_reduction_data
    (data : ConcreteRiemannHypothesisReductionData) :
    RiemannHypothesis ↔ data.lambda_seqq = 0 :=
  data.rh_characterization

theorem rh_iff_lambda_seqq_eq_zero_of_zsym_lambda_data
    (data : ConcreteLambdaSeqqData)
    (theory : ConcreteLambdaSeqqTheoryData data.toValueData) :
    RiemannHypothesis ↔
      (ConcreteRiemannHypothesisReductionData.ofZSymLambdaData data theory).lambda_seqq = 0 :=
  theory.rh_iff_lambda_seqq_eq_zero

theorem rh_iff_lambda_seqq_eq_zero_of_value_data_and_theory
    (data : ConcreteLambdaSeqqValueData)
    (theory : ConcreteLambdaSeqqTheoryData data) :
    RiemannHypothesis ↔ data.lambda_seqq = 0 :=
  theory.rh_iff_lambda_seqq_eq_zero

theorem completed_object_has_newman_representation_of_zsym_heat_reduction
    (data : ZSymConcreteHeatReductionData) :
    ∀ s, data.completedObject s = data.heatFlowObject s :=
  data.completed_object_equals_heat_flow_model

theorem heat_deformation_scaling_law_of_zsym_heat_reduction
  (_data : ZSymConcreteHeatReductionData) :
    ∀ μ t c : ℝ,
      heat_deformation (heat_deformation μ t) c = heat_deformation μ (t + c) := by
  intro μ t c
  simp [heat_deformation, add_assoc]

theorem RH_iff_LambdaSEq_eq_zero
    (data : ZSymConcreteHeatReductionData)
    (theory : ZSymConcreteHeatTheoryData data) :
    RiemannHypothesis ↔ data.lambdaData.lambda_seqq = 0 :=
  theory.rh_iff_lambda_seqq_eq_zero

theorem heat_flow_reduction_Zsym
    (data : ZSymConcreteHeatReductionData)
    (theory : ZSymConcreteHeatTheoryData data) :
    RiemannHypothesis ↔ data.lambdaData.lambda_seqq = 0 :=
  RH_iff_LambdaSEq_eq_zero data theory

theorem RH_iff_LambdaSEq_eq_zero_of_newman_witness
    (data : ZSymNewmanScalingData)
    (witness : ZSymNewmanRHWitness data) :
    RiemannHypothesis ↔ data.lambdaData.lambda_seqq = 0 :=
  RH_iff_LambdaSEq_eq_zero data.toZSymConcreteHeatReductionData
    (ZSymConcreteHeatTheoryData.ofNewmanRHWitness witness)

theorem heat_flow_reduction_Zsym_of_newman_witness
    (data : ZSymNewmanScalingData)
    (witness : ZSymNewmanRHWitness data) :
    RiemannHypothesis ↔ data.lambdaData.lambda_seqq = 0 :=
  RH_iff_LambdaSEq_eq_zero_of_newman_witness data witness

theorem RH_iff_LambdaSEq_eq_zero_of_concrete_lambda_data
    (data : ConcreteLambdaSeqqData)
    (theory : ConcreteLambdaSeqqTheoryData data.toValueData) :
    RiemannHypothesis ↔
      (ZSymNewmanScalingData.ofConcreteLambdaSeqqData data).lambdaData.lambda_seqq = 0 :=
  RH_iff_LambdaSEq_eq_zero_of_newman_witness
    (ZSymNewmanScalingData.ofConcreteLambdaSeqqData data)
    (ZSymNewmanRHWitness.ofConcreteLambdaSeqqData data theory)

theorem heat_flow_reduction_Zsym_of_concrete_lambda_data
    (data : ConcreteLambdaSeqqData)
    (theory : ConcreteLambdaSeqqTheoryData data.toValueData) :
    RiemannHypothesis ↔
      (ZSymNewmanScalingData.ofConcreteLambdaSeqqData data).lambdaData.lambda_seqq = 0 :=
  RH_iff_LambdaSEq_eq_zero_of_concrete_lambda_data data theory

theorem heat_flow_reduction_Zsym_of_value_data_and_theory
    (data : ConcreteLambdaSeqqValueData)
    (theory : ConcreteLambdaSeqqTheoryData data) :
    RiemannHypothesis ↔
      (data.toZSymConcreteHeatReductionData).lambdaData.lambda_seqq = 0 := by
  simpa [ConcreteLambdaSeqqValueData.toZSymConcreteHeatReductionData,
    ConcreteLambdaSeqqValueData.toZSymConcreteLambdaValueData] using
    theory.rh_iff_lambda_seqq_eq_zero

abbrev rh_heat_model (_ctx : RHReductionContext) : Prop :=
  RiemannHypothesis

theorem newman_scaling_law (μ t c : ℝ) :
    heat_deformation (heat_deformation μ t) c = heat_deformation μ (t + c) := by
  simp [heat_deformation, add_assoc]

theorem rh_iff_lambda_seqq_eq_zero (ctx : RHReductionContext) :
    rh_heat_model ctx ↔ ctx.lambda_seqq = 0 :=
  ctx.rh_characterization

abbrev Lambda_SEq_eq_zero (ctx : RHReductionContext) : Prop :=
  ctx.lambda_seqq = 0

end SymSeq
