import SymSeq.Arithmetic.PrimeTransfer.Residue

/-!
# Prime Shell Sectors

This file turns the abstract shell data into concrete unary and binary sector
predicates. It is the thin interface layer used by the additive Goldbach-style
channel.
-/

namespace SymSeq

def ShellSector {X : SeqSEqObject} {primeData : PrimeCoreData X}
    (shellData : ShellData X primeData) (p : X.Word) : X.Word → Prop :=
  shellData.Shell p

def TwoPrimeSector {X : SeqSEqObject} {primeData : PrimeCoreData X}
    (shellData : ShellData X primeData) (p q : X.Word) : X.Word → Prop :=
  shellData.TwoPrime p q

end SymSeq
