import SymSeq.Models.ZSymPrime.PrimeResidue

/-!
# Additive Kernel for `Z_sym`

This file defines the concrete additive prime kernel on `Z_sym` prime-block
words. In the current model it is the simplest possible ordered two-prime count.
-/

namespace SymSeq

def canonical_additive_prime_kernel_zsym : ZSymPrimeBlockWord → Nat :=
  List.length

abbrev canonical_additive_prime_kernel_Zsym := canonical_additive_prime_kernel_zsym

theorem canonical_additive_prime_kernel_realizes_ordered_two_prime_sectors
    (p q : PositiveCoreWord) (_hp : zsym_prime_cores p) (_hq : zsym_prime_cores q) :
    canonical_additive_prime_kernel_zsym (prime_block_word_of p q) = 2 := by
  simp [canonical_additive_prime_kernel_zsym, prime_block_word_of]

end SymSeq
