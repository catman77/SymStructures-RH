import SymSeq.Models.ZSymPrime.PrimeResidue
import SymSeq.Models.ZSymPrime.AdditiveKernel

/-!
# Example: Goldbach Sector in `Z_sym`

This file records a small worked example of the additive prime-transfer layer:
the ordered two-prime sector is identified with the corresponding prime-block
word and counted by the additive kernel.
-/

namespace SymSeq

theorem example_goldbach_sector_is_prime_block_word (p q : PositiveCoreWord) :
    zsym_goldbach_sector p q = prime_block_word_of p q := by
  rfl

theorem example_additive_prime_kernel_counts_two_blocks (p q : PositiveCoreWord)
    (hp : zsym_prime_cores p) (hq : zsym_prime_cores q) :
    canonical_additive_prime_kernel_zsym (zsym_goldbach_sector p q) = 2 := by
  simpa [zsym_goldbach_sector] using
    canonical_additive_prime_kernel_realizes_ordered_two_prime_sectors p q hp hq

end SymSeq
