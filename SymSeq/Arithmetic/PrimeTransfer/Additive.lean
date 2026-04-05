import SymSeq.Arithmetic.PrimeTransfer.Shells

/-!
# Additive Prime-Transfer Channel

This file packages the additive counting side of the prime-transfer story. It
counts sector objects and derives the basic two-prime realization statements
from shell realizability.
-/

namespace SymSeq

def additiveSectorCount {X : SeqSEqObject} (sectorWords : List X.Word) : Nat :=
  sectorWords.length

theorem shell_realization_of_two_prime_sector {X : SeqSEqObject}
    {primeData : PrimeCoreData X} (shellData : ShellData X primeData)
    (hshell : ShellRealizability primeData shellData)
    (p q : X.Word) (hp : primeData.P p) (hq : primeData.P q) :
    ∃ w : X.Word, TwoPrimeSector shellData p q w :=
  hshell p q hp hq

theorem additive_kernel_counts_sector_objects {X : SeqSEqObject} (sectorWords : List X.Word) :
    ∃ n : Nat, additiveSectorCount sectorWords = n :=
  ⟨additiveSectorCount sectorWords, rfl⟩

theorem additive_goldbach_channel {X : SeqSEqObject}
    {primeData : PrimeCoreData X} (shellData : ShellData X primeData)
    (hshell : ShellRealizability primeData shellData)
    (p q : X.Word) (hp : primeData.P p) (hq : primeData.P q) :
    ∃ w : X.Word, TwoPrimeSector shellData p q w :=
  shell_realization_of_two_prime_sector shellData hshell p q hp hq

end SymSeq
