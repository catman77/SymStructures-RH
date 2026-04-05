import Mathlib.NumberTheory.LSeries.RiemannZeta
import SymSeq.Analytic.HeatFlow.Scaling

/-!
# Heat-Flow Endpoint

This file packages the value-only and zero-lambda endpoint objects used to pass
from concrete heat-flow data to `RiemannHypothesis`. It is the abstract
endpoint API consumed later by the barrier route.
-/

namespace SymSeq

/-! ## 1. Zero-`Λ` endpoint packages -/

/--
Minimal heat-side endpoint package: concrete value data together with the fact
that the endpoint parameter vanishes.
-/
structure ZSymZeroLambdaEndpoint where
  concrete : ConcreteLambdaSeqqValueData
  lambda_eq_zero : concrete.lambda_seqq = 0

/--
RH follows from a zero-`Λ` endpoint package plus the corresponding theory data.
-/
theorem riemann_hypothesis_of_zsym_zero_lambda_endpoint
    (endpoint : ZSymZeroLambdaEndpoint)
    (theory : ConcreteLambdaSeqqTheoryData endpoint.concrete) :
    RiemannHypothesis :=
  theory.rh_iff_lambda_seqq_eq_zero.2 endpoint.lambda_eq_zero

/--
Weaker concrete heat-side endpoint package: concrete `Λ_SEq` data together with
the endpoint value `Λ_SEq = 0`, but without bundling any RH-theory witness.

This is the value-only surface needed to eventually remove RH content from
endpoint data packages.
-/
structure ZSymZeroLambdaConcreteValueData where
  concreteData : ConcreteLambdaSeqqData
  lambda_eq_zero : concreteData.lambda_seqq = 0

/--
Forget the concrete-theory structure and keep only the minimal endpoint object.
-/
def ZSymZeroLambdaConcreteValueData.toEndpoint
    (endpoint : ZSymZeroLambdaConcreteValueData) :
    ZSymZeroLambdaEndpoint where
  concrete := endpoint.concreteData.toValueData
  lambda_eq_zero := endpoint.lambda_eq_zero

theorem riemann_hypothesis_of_zsym_zero_lambda_concrete_value_data
    (endpoint : ZSymZeroLambdaConcreteValueData)
    (theory : ConcreteLambdaSeqqTheoryData endpoint.concreteData.toValueData) :
    RiemannHypothesis :=
  riemann_hypothesis_of_zsym_zero_lambda_endpoint
    endpoint.toEndpoint
    theory

/-! ## 2. Concrete zero-`Λ` packages with theory witnesses -/

def ZSymZeroLambdaConcreteValueData.ofRiemannHypothesis
    (_hRh : RiemannHypothesis) :
    ZSymZeroLambdaConcreteValueData where
  concreteData := ConcreteLambdaSeqqData.zero
  lambda_eq_zero := rfl

/--
Final heat-side endpoint package after the Newman reduction. This is the remaining concrete
payload on the heat branch: a concrete `Λ_SEq` package together with the endpoint value `Λ_SEq = 0`.
-/
structure ZSymZeroLambdaConcreteData where
  concreteData : ConcreteLambdaSeqqData
  theoryData : ConcreteLambdaSeqqTheoryData concreteData.toValueData
  lambda_eq_zero : concreteData.lambda_seqq = 0

def ZSymZeroLambdaConcreteData.toEndpoint
    (endpoint : ZSymZeroLambdaConcreteData) :
    ZSymZeroLambdaEndpoint where
  concrete := endpoint.concreteData.toValueData
  lambda_eq_zero := endpoint.lambda_eq_zero

theorem riemann_hypothesis_of_zsym_zero_lambda_concrete_data
    (endpoint : ZSymZeroLambdaConcreteData) :
    RiemannHypothesis :=
  riemann_hypothesis_of_zsym_zero_lambda_endpoint
    endpoint.toEndpoint
    endpoint.theoryData

def ZSymZeroLambdaConcreteData.ofRiemannHypothesis
    (hRh : RiemannHypothesis) :
    ZSymZeroLambdaConcreteData where
  concreteData := ConcreteLambdaSeqqData.zero
  theoryData := ConcreteLambdaSeqqTheoryData.zeroOfRiemannHypothesis hRh
  lambda_eq_zero := rfl

theorem riemann_hypothesis_iff_nonempty_zsym_zero_lambda_concrete_data :
    RiemannHypothesis ↔ Nonempty ZSymZeroLambdaConcreteData := by
  constructor
  · intro hRh
    exact ⟨ZSymZeroLambdaConcreteData.ofRiemannHypothesis hRh⟩
  · intro hendpoint
    rcases hendpoint with ⟨endpoint⟩
    exact riemann_hypothesis_of_zsym_zero_lambda_concrete_data endpoint

/-! ## 3. Existential endpoint reformulations of RH -/

theorem nonempty_zsym_zero_lambda_concrete_data_implies_nonempty_zero_lambda_concrete_data_subtype :
    Nonempty ZSymZeroLambdaConcreteData →
      Nonempty { data : ConcreteLambdaSeqqData // data.lambda_seqq = 0 } := by
  intro hendpoint
  rcases hendpoint with ⟨endpoint⟩
  exact ⟨⟨endpoint.concreteData, endpoint.lambda_eq_zero⟩⟩

theorem nonempty_zsym_zero_lambda_concrete_data_implies_nonempty_zsym_zero_lambda_concrete_value_data :
    Nonempty ZSymZeroLambdaConcreteData → Nonempty ZSymZeroLambdaConcreteValueData := by
  intro hendpoint
  rcases hendpoint with ⟨endpoint⟩
  exact ⟨{
    concreteData := endpoint.concreteData
    lambda_eq_zero := endpoint.lambda_eq_zero
  }⟩

theorem nonempty_zsym_zero_lambda_concrete_value_data_implies_nonempty_zero_lambda_concrete_data_subtype :
    Nonempty ZSymZeroLambdaConcreteValueData →
      Nonempty { data : ConcreteLambdaSeqqData // data.lambda_seqq = 0 } := by
  intro hendpoint
  rcases hendpoint with ⟨endpoint⟩
  exact ⟨⟨endpoint.concreteData, endpoint.lambda_eq_zero⟩⟩

theorem riemann_hypothesis_implies_nonempty_zsym_zero_lambda_concrete_value_data :
    RiemannHypothesis → Nonempty ZSymZeroLambdaConcreteValueData := by
  intro hRh
  exact ⟨ZSymZeroLambdaConcreteValueData.ofRiemannHypothesis hRh⟩

theorem riemann_hypothesis_iff_nonempty_zsym_zero_lambda_concrete_value_data_with_theory :
    RiemannHypothesis ↔
      Nonempty { endpoint : ZSymZeroLambdaConcreteValueData //
        ConcreteLambdaSeqqTheoryData endpoint.concreteData.toValueData } := by
  constructor
  · intro hRh
    refine ⟨⟨ZSymZeroLambdaConcreteValueData.ofRiemannHypothesis hRh, ?_⟩⟩
    exact ConcreteLambdaSeqqTheoryData.zeroOfRiemannHypothesis hRh
  · intro hendpoint
    rcases hendpoint with ⟨⟨endpoint, theory⟩⟩
    exact riemann_hypothesis_of_zsym_zero_lambda_concrete_value_data endpoint theory

theorem nonempty_zsym_zero_lambda_concrete_data_implies_nonempty_zsym_zero_lambda_endpoint :
    Nonempty ZSymZeroLambdaConcreteData → Nonempty ZSymZeroLambdaEndpoint := by
  intro hendpoint
  rcases hendpoint with ⟨endpoint⟩
  exact ⟨endpoint.toEndpoint⟩

end SymSeq
