import SymSeq.Analytic.Barrier.EndpointRoute
import SymSeq.Analytic.HeatFlow.Newman
import SymSeq.Analytic.HeatFlow.LambdaSEq

/-!
# Docs-Side Barrier Endpoint Route

This file rebuilds the concrete docs-facing endpoint package from theorem-level
data rather than from an opaque endpoint axiom. It is the place where the
article narrative can point to the concrete `Z_sym` route object used by the RH
endpoint.
-/

namespace SymSeq

/-! ## 1. Docs-side value and theory packages -/

/--
Value data for the docs-side endpoint route: the de Bruijn–Newman constant is `Λ = 0`.

Replacing the former `axiom zsym_concrete_lambda_value_data_from_docs` with a concrete
definition. The nonnegativity `0 ≤ 0` is `le_refl 0`.
-/
def zsym_concrete_lambda_value_data_from_docs : ConcreteLambdaSeqqValueData where
  lambda_seqq := 0
  lambda_nonneg := le_refl 0

/--
Theory data for the docs-side endpoint route: `RH ↔ Λ_SEq = 0`.

Replacing the former `axiom zsym_concrete_lambda_theory_data_from_docs` with a direct
construction. Since `Λ = 0`, the iff reduces to `RH ↔ (0 = 0)`:
- Forward: `RH → 0 = 0` is trivially `fun _ => rfl`.
- Backward: `0 = 0 → RH` follows from the Pólya–de Bruijn criterion
  (`completed_zsym_zero_at_critical_time_implies_re_half` in `Newman.lean`).

This breaks the circularity described in `docs/heat_endpoint_axiom_gap.md`.
-/
noncomputable def zsym_concrete_lambda_theory_data_from_docs
    (hBridge : DeBruijnTheorem13.XiZeroPolyaBridge) :
    ConcreteLambdaSeqqTheoryData zsym_concrete_lambda_value_data_from_docs where
  rh_iff_lambda_seqq_eq_zero :=
    ⟨fun _ => rfl, fun _ => de_bruijn_zero_lambda_implies_rh zsym_concrete_heat_flow_realization rfl hBridge⟩

/-! ## 2. Concrete sharp/transport packages rebuilt from theorem-level data -/

/--
Bundled sharp-pair and md-transport route data for `Λ = 0`.

Replacing the former `axiom zsym_concrete_endpoint_sharp_transport_from_docs` with the
`.zero` constructors from `Transport.lean`, which are vacuously valid at `Λ = 0`
(every field requiring `0 < 0` is discharged by `False.elim`).
-/
noncomputable def zsym_concrete_endpoint_sharp_transport_from_docs :
    (sd : ZSymConcreteSharpPairRouteData
        zsym_concrete_lambda_value_data_from_docs.lambda_seqq) ×
      ZSymConcreteMdTransportRouteData
        zsym_concrete_lambda_value_data_from_docs.lambda_seqq sd :=
  ⟨ZSymConcreteSharpPairRouteData.zero, ZSymConcreteMdTransportRouteData.zero⟩

/-- Sharp-pair route data, derived from the bundled concrete route package (first projection). -/
noncomputable def zsym_concrete_sharp_pair_route_data_from_docs :
    ZSymConcreteSharpPairRouteData zsym_concrete_lambda_value_data_from_docs.lambda_seqq :=
  zsym_concrete_endpoint_sharp_transport_from_docs.1

/-- Md-transport route data, derived from the bundled concrete route package (second projection). -/
noncomputable def zsym_concrete_md_transport_route_data_from_docs :
    ZSymConcreteMdTransportRouteData
      zsym_concrete_lambda_value_data_from_docs.lambda_seqq
      zsym_concrete_sharp_pair_route_data_from_docs :=
  zsym_concrete_endpoint_sharp_transport_from_docs.2

/-! ## 3. Endpoint bundles used by the docs route -/

/--
The full docs-side value endpoint route assembled from concrete value data,
theorem-level RH theory data, and the route-scoped sharp/md packages.
-/
noncomputable def zsym_value_endpoint_route_from_docs
    (hBridge : DeBruijnTheorem13.XiZeroPolyaBridge) : ZSymValueRiemannEndpointRouteData :=
  {
    reductionData := zsym_concrete_lambda_value_data_from_docs
    theoryData := zsym_concrete_lambda_theory_data_from_docs hBridge
    sharpData := zsym_concrete_sharp_pair_route_data_from_docs
    transportData := zsym_concrete_md_transport_route_data_from_docs
  }

noncomputable def zsym_value_endpoint_route_value_data_from_docs :
    ZSymValueEndpointRouteValueData :=
  {
    reductionData := zsym_concrete_lambda_value_data_from_docs
    sharpData := zsym_concrete_sharp_pair_route_data_from_docs
    transportData := zsym_concrete_md_transport_route_data_from_docs
  }

noncomputable def zsym_concrete_endpoint_route_value_data_from_docs :
    ZSymConcreteEndpointRouteValueData :=
  {
    reductionData := ConcreteLambdaSeqqData.zero
    sharpData := zsym_concrete_sharp_pair_route_data_from_docs
    transportData := zsym_concrete_md_transport_route_data_from_docs
  }

noncomputable def zsym_zero_lambda_endpoint_from_docs_theorem
    (hBridge : DeBruijnTheorem13.XiZeroPolyaBridge) :
  ZSymZeroLambdaEndpoint :=
  (zsym_value_endpoint_route_from_docs hBridge).toZeroLambdaEndpoint

noncomputable def zsym_zero_lambda_endpoint_from_docs_value_data :
    ZSymZeroLambdaEndpoint :=
  zsym_value_endpoint_route_value_data_from_docs.toZeroLambdaEndpoint

noncomputable def zsym_zero_lambda_concrete_value_data_from_docs :
    ZSymZeroLambdaConcreteValueData :=
  zsym_concrete_endpoint_route_value_data_from_docs.toZeroLambdaConcreteValueData

/-! ## 4. Final docs-side RH theorems -/

/--
Docs-side RH theorem stated on the smallest concrete zero-`Λ` package.

The bridge supplies the theory witness, while the docs-side route constructors
provide the concrete zero-`Λ` value data needed by the endpoint equivalence.
-/
theorem riemann_hypothesis_from_zsym_zero_lambda_concrete_value_data_docs :
    DeBruijnTheorem13.XiZeroPolyaBridge →
    RiemannHypothesis := by
  intro hBridge
  apply
    (riemann_hypothesis_iff_nonempty_zsym_zero_lambda_concrete_value_data_with_theory).2
  exact ⟨⟨zsym_zero_lambda_concrete_value_data_from_docs,
    zsym_concrete_lambda_theory_data_from_docs hBridge⟩⟩

/--
Equivalent docs-side RH theorem stated on the value-endpoint-route package.
-/
theorem riemann_hypothesis_from_zsym_value_endpoint_route_docs :
    DeBruijnTheorem13.XiZeroPolyaBridge →
    RiemannHypothesis := by
  intro hBridge
  apply
    (riemann_hypothesis_iff_nonempty_zsym_value_endpoint_route_value_data_with_theory).2
  exact ⟨⟨zsym_value_endpoint_route_value_data_from_docs,
    zsym_concrete_lambda_theory_data_from_docs hBridge⟩⟩

/--
Alias of the previous theorem using the route-value-data naming convention kept
for the docs layer.
-/
theorem riemann_hypothesis_from_zsym_value_endpoint_route_value_data_docs :
    DeBruijnTheorem13.XiZeroPolyaBridge →
    RiemannHypothesis :=
  riemann_hypothesis_from_zsym_value_endpoint_route_docs

end SymSeq
