import SymSeq.Models.ZSymPrime.PositiveCore

/-!
# Prime Cores for `Z_sym`

This file identifies which positive cores count as prime in the concrete
`Z_sym` model and packages the resulting `PrimeCoreData`.
-/

namespace SymSeq

def zsym_prime_cores (core : PositiveCoreWord) : Prop :=
  Nat.Prime core.exponent

def zsym_prime_core_data : PrimeCoreData zsym_object where
  P := fun w => ∃ core : PositiveCoreWord, core.toWord = w ∧ zsym_prime_cores core

theorem zsym_prime_core_arithmetic_characterization (core : PositiveCoreWord) :
    zsym_prime_cores core ↔ Nat.Prime core.exponent := by
  rfl

end SymSeq
