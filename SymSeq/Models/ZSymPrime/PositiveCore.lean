import SymSeq.Arithmetic.PrimeTransfer.Data
import SymSeq.Models.ZSym.Object

/-!
# Positive Cores for `Z_sym`

This file defines the positive-core words used as the basic multiplicative
atoms in the prime-flavoured `Z_sym` model. A positive core is encoded by a
positive exponent and expanded as a repeated positive word.
-/

namespace SymSeq

structure PositiveCoreWord where
  exponent : Nat
  positive : 0 < exponent

def PositiveCoreWord.toWord (core : PositiveCoreWord) : zsym_object.Word :=
  List.replicate core.exponent ZSymAtom.S

@[simp] theorem positiveCore_toWord_length (core : PositiveCoreWord) :
    core.toWord.length = core.exponent := by
  simp [PositiveCoreWord.toWord]

def PositiveCoreWord.mul (a b : PositiveCoreWord) : PositiveCoreWord where
  exponent := a.exponent * b.exponent
  positive := Nat.mul_pos a.positive b.positive

def PositiveCoreWord.one : PositiveCoreWord where
  exponent := 1
  positive := by decide

structure PositiveCoreMonoid where
  carrier : Type
  one_mul : carrier
  boxtimes : carrier → carrier → carrier
  toWord : carrier → zsym_object.Word

def zsym_positive_core_monoid : PositiveCoreMonoid where
  carrier := PositiveCoreWord
  one_mul := PositiveCoreWord.one
  boxtimes := PositiveCoreWord.mul
  toWord := PositiveCoreWord.toWord

def zsym_positive_core_mulData : MulLayerData zsym_object where
  boxtimes := fun w v => w ++ v
  one_mul := []
  nu := List.length

abbrev PositiveCoreMonoid_Zsym := zsym_positive_core_monoid

end SymSeq
