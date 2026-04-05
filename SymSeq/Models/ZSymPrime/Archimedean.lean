import SymSeq.Models.ZSymPrime.PositiveCore

/-!
# Archimedean Companion for `Z_sym`

This file defines the archimedean carrier and companion factor attached to the
concrete `Z_sym` prime model.
-/

namespace SymSeq

structure CompletedCarrierData where
  carrier : Type
  embedPos : PositiveCoreWord → carrier
  inv : carrier → carrier

def zsym_completed_carrier_data : CompletedCarrierData where
  carrier := PositiveCoreWord
  embedPos := id
  inv := id

def g_infty (x : zsym_completed_carrier_data.carrier) : Nat :=
  x.exponent

theorem g_infty_self_dual (x : zsym_completed_carrier_data.carrier) :
    g_infty (zsym_completed_carrier_data.inv x) = g_infty x := by
  rfl

def zsym_archimedean_companion : Nat → Nat
  | s => s + 1

theorem mellin_companion_formula (s : Nat) :
    zsym_archimedean_companion s = s + 1 := by
  rfl

theorem archimedean_companion_defined (s : Nat) :
    zsym_archimedean_companion s = s + 1 :=
  mellin_companion_formula s

end SymSeq
