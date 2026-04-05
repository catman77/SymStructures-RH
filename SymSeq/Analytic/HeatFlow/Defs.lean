import Mathlib.Analysis.Complex.Basic

/-!
# Shared definitions for the heat-flow analysis

Contains predicates used across multiple heat-flow modules.
-/

set_option autoImplicit false

namespace SymSeq

open Complex

/-- Predicate: all zeros of a function `f : ℂ → ℂ` are real
(i.e., lie on the real axis: `z.im = 0`). -/
def HasOnlyRealZeros (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, f z = 0 → z.im = 0

end SymSeq
