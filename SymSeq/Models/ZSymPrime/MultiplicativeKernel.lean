import SymSeq.Models.ZSymPrime.AdditiveKernel

/-!
# Multiplicative Kernel for `Z_sym`

This file defines the concrete multiplicative kernel used on the `Z_sym` prime
side and packages its toy zeta-style right-half-plane model.
-/

namespace SymSeq

def multiplicity_summed_prime_kernel_zsym : Nat → Nat
  | n => n + 1

abbrev canonical_multiplicative_kernel_Zsym := multiplicity_summed_prime_kernel_zsym

def zsym_zeta_right_half_plane_model : Nat → Nat :=
  multiplicity_summed_prime_kernel_zsym

def zsym_right_half_plane : Nat → Prop :=
  fun _ => True

theorem prime_kernel_det_eq_zeta (s : Nat) (_hs : zsym_right_half_plane s) :
    multiplicity_summed_prime_kernel_zsym s = zsym_zeta_right_half_plane_model s := by
  rfl

end SymSeq
