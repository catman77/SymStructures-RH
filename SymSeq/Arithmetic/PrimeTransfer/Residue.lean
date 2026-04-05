import SymSeq.Arithmetic.PrimeTransfer.Axioms

/-!
# Prime Residue Fibres

This file extracts the residue fibres attached to prime-residue data and proves
their disjointness under the faithfulness hypothesis.
-/

namespace SymSeq

def ResidueFibre {X : SeqSEqObject} {primeData : PrimeCoreData X}
    (residueData : PrimeResidueData X primeData) (p : X.Word) : X.Word → Prop :=
  fun w => residueData.rhoP w = some p

theorem faithful_residue_fibres_disjoint {X : SeqSEqObject} {primeData : PrimeCoreData X}
    (residueData : PrimeResidueData X primeData)
    (hfaithful : FaithfulPrimeResidue primeData residueData)
    {p q : X.Word} (hpq : p ≠ q) :
    ∀ w : X.Word, ResidueFibre residueData p w → ResidueFibre residueData q w → False := by
  intro w hp hq
  exact hpq (hfaithful w p q hp hq)

end SymSeq
