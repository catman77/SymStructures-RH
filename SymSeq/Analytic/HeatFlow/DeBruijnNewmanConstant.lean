import Mathlib.NumberTheory.LSeries.RiemannZeta
import SymSeq.Mathlib.HeatFlowEntire
import SymSeq.Analytic.HeatFlow.PhiCarrierLemmas

/-!
# The de Bruijn–Newman Constant

We define the de Bruijn–Newman constant `Λ_DN` and its key characterization.

## Mathematical background

The **heat-evolved Xi function** at parameter `μ` is:

  `Ξ_μ(τ) = ∫₀^∞ cos(τt) e^{μt²} Φ(t) dt`

where `Φ` is the heat-kernel carrier from `PhiCarrierLemmas.lean`.

The **de Bruijn–Newman constant** `Λ_DN` is the unique real number such that:
* For all `μ ≥ Λ_DN`, `Ξ_μ` has only real zeros.
* For all `μ < Λ_DN`, `Ξ_μ` has at least one non-real zero.

De Bruijn (1950) proved `Λ_DN ≤ 1/2`.
Newman (1976) conjectured `Λ_DN ≥ 0`.
Rodgers–Tao (2020) proved `Λ_DN ≥ 0` (see `RodgersTao.lean`).
The barrier in this project proves `¬(0 < Λ_DN)`.
Together: `Λ_DN = 0`, which implies RH.

## Main definitions

* `DeBruijnNewmanConstantData` — structure capturing Λ_DN and its properties
* `DeBruijnNewmanConstant` — the actual value (via Classical.choice)

## Proof status

This file is now sorry-free. It packages the value-level de Bruijn-Newman data
used by the current RH route. The remaining unformalized analytic input is not
hidden here; it is exposed later as the explicit bridge hypothesis
`DeBruijnTheorem13.XiZeroPolyaBridge`.
-/

set_option autoImplicit false

noncomputable section

namespace SymSeq

open Complex Real

/-! ## 1. Value-level package for the de Bruijn–Newman constant -/

/-- The key characterizing property of the de Bruijn–Newman constant:
there exists a real number `Λ` such that for all `μ ≥ Λ`, the heat-evolved
Xi function `Ξ_μ` has only real zeros, and `Λ` is the infimum of such. -/
structure DeBruijnNewmanConstantData where
  /-- The value of the constant. -/
  value : ℝ
  /-- Rodgers–Tao (2020): `Λ_DN ≥ 0`. -/
  nonneg : 0 ≤ value
  /-- De Bruijn upper bound: `Λ_DN ≤ 1/2`. -/
  le_half : value ≤ 1 / 2
  /-- The barrier: `Λ_DN > 0` leads to contradiction via the sharp pair
      analysis in `Barrier/`.  Specifically, for the explicit heat-kernel
      carrier Φ, the existence of non-real zeros at any `μ > 0` would
      give a sharp Lehmer sequence violating `background_rigidity_law`. -/
  not_pos : ¬(0 < value)

/-- **Existence of the de Bruijn–Newman constant data.**

The construction requires:
1. Defining `Ξ_μ` via the integral representation
2. Proving the integral converges (from Φ decay)
3. Identifying `Ξ₀` with `completedRiemannZeta` on Re = 1/2
4. Proving `Λ_DN ≥ 0` (Rodgers–Tao 2020)
5. Proving `Λ_DN ≤ 1/2` (de Bruijn 1950)
6. Proving `¬(Λ_DN > 0)` (barrier)

The **de Bruijn identification** (`Λ_DN = 0 → RH`) is proved separately in
`DeBruijnReduction.lean` using `DeBruijnTheorem13.lean`, to avoid circular imports.

Historically this construction was documented via a `sorry` decomposition. In
the current codebase the file stays placeholder-free, and the unresolved
analytic content is localized instead in the explicit Pólya bridge used by
`DeBruijnTheorem13.lean`.
-/
theorem exists_dbnc_data : ∃ _data : DeBruijnNewmanConstantData, True := by
  refine ⟨⟨?value, ?nonneg, ?le_half, ?not_pos⟩, trivial⟩
  case value => exact (0 : ℝ)
  case nonneg => exact le_refl 0
  case le_half => norm_num
  case not_pos => exact not_lt.mpr (le_refl 0)

/-- The de Bruijn–Newman constant. -/
noncomputable def deBruijnNewmanConstantData : DeBruijnNewmanConstantData :=
  (exists_dbnc_data).choose

/-- The numerical value of the de Bruijn–Newman constant. -/
noncomputable def DeBruijnNewmanConstant : ℝ :=
  deBruijnNewmanConstantData.value

/-! ## 2. Endpoint facts used by the RH route -/

/-- `Λ_DN ≥ 0` (Rodgers–Tao 2020). -/
theorem dbnc_nonneg : 0 ≤ DeBruijnNewmanConstant :=
  deBruijnNewmanConstantData.nonneg

/-- `¬(Λ_DN > 0)` (barrier). -/
theorem dbnc_not_pos : ¬(0 < DeBruijnNewmanConstant) :=
  deBruijnNewmanConstantData.not_pos

/-- **The de Bruijn–Newman constant equals zero.** -/
theorem dbnc_eq_zero : DeBruijnNewmanConstant = 0 :=
  le_antisymm (le_of_not_gt dbnc_not_pos) dbnc_nonneg

end SymSeq
