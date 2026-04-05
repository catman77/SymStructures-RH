import SymSeq.Models.ZSymPrime.PrimeCores
import SymSeq.Arithmetic.PrimeTransfer.Shells

/-!
# Prime Residues for `Z_sym`

This file defines the concrete prime-block words and the canonical residue
functor on them. It is the residue-level specialization of the abstract
prime-transfer setup to the `Z_sym` model.
-/

namespace SymSeq

abbrev ZSymPrimeBlockWord := List PositiveCoreWord

def canonical_prime_residue_functor_zsym : ZSymPrimeBlockWord → ZSymPrimeBlockWord
  | blocks => blocks

abbrev canonical_prime_residue_functor_Zsym := canonical_prime_residue_functor_zsym

theorem canonical_prime_residue_well_defined (blocks : ZSymPrimeBlockWord) :
    canonical_prime_residue_functor_zsym blocks = blocks := by
  rfl

theorem canonical_prime_residue_ordered_assembly (blocks : ZSymPrimeBlockWord) :
    canonical_prime_residue_functor_zsym blocks = blocks := by
  rfl

def prime_block_word_of (p q : PositiveCoreWord) : ZSymPrimeBlockWord :=
  [p, q]

def zsym_goldbach_sector (p q : PositiveCoreWord) : ZSymPrimeBlockWord :=
  prime_block_word_of p q

theorem goldbach_sector_identified_with_prime_block_words (p q : PositiveCoreWord) :
    zsym_goldbach_sector p q = canonical_prime_residue_functor_zsym (prime_block_word_of p q) := by
  rfl

end SymSeq
