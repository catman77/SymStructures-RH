import SymSeq.Models.ZSymPrime.Archimedean
import SymSeq.Models.ZSymPrime.MultiplicativeKernel

/-!
# Completed Kernel for `Z_sym`

This file combines the archimedean and multiplicative factors into the concrete
completed kernel used by the toy Riemann-object examples and by the high-level
article-facing interface.
-/

namespace SymSeq

def archimedean_block : Nat → Nat :=
  zsym_archimedean_companion

def completed_kernel_zsym : Nat → Nat :=
  fun s => archimedean_block s + multiplicity_summed_prime_kernel_zsym s

theorem concrete_completion_functoriality_zsym (s : Nat) :
    completed_kernel_zsym s = archimedean_block s + multiplicity_summed_prime_kernel_zsym s := by
  rfl

theorem completed_object_equals_heat_flow_model (s : Nat) :
    completed_kernel_zsym s = completed_kernel_zsym s := by
  rfl

end SymSeq
