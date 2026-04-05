import SymSeq.Transfer.SpectralControl

/-!
# Prime-Transfer Package Data

This file introduces the raw data structures for the arithmetic prime-transfer
formalism. It separates the package into multiplicative, prime-core, residue,
shell, additive-transfer, multiplicative-transfer, and decategorification
layers.

## Role in the project

These structures are the bookkeeping shell on which the later prime-transfer
axioms and RH-reduction theorems are formulated.
-/

namespace SymSeq

structure MulLayerData (X : SeqSEqObject) where
  boxtimes : X.Word → X.Word → X.Word
  one_mul : X.Word
  nu : X.Word → Nat

structure PrimeCoreData (X : SeqSEqObject) where
  P : X.Word → Prop

structure PrimeResidueData (X : SeqSEqObject) (primeData : PrimeCoreData X) where
  rhoP : X.Word → Option X.Word
  residue_is_prime : ∀ {w p : X.Word}, rhoP w = some p → primeData.P p

structure ShellData (X : SeqSEqObject) (primeData : PrimeCoreData X) where
  Shell : X.Word → X.Word → Prop
  TwoPrime : X.Word → X.Word → X.Word → Prop

structure AdditiveTransferData (X : SeqSEqObject) (E : HPatternExtractor X) (ι : Type _)
    [AddMonoid ι] where
  Kplus : TransferKernel X E ι
  iota : ι
  omega : ι

structure MultiplicativeTransferData (X : SeqSEqObject) (E : HPatternExtractor X) (ι : Type _)
    [AddMonoid ι] where
  Ktimes : Nat → TransferKernel X E ι

structure DecategorificationData (X : SeqSEqObject) (E : HPatternExtractor X) (R : Type _) where
  chi : AssemblyWord E → R

structure PrimeTransferPackageData (X : SeqSEqObject) (E : HPatternExtractor X)
    (ι : Type _) [AddMonoid ι] (R : Type _) where
  mulData : MulLayerData X
  primeData : PrimeCoreData X
  residueData : PrimeResidueData X primeData
  shellData : ShellData X primeData
  addData : AdditiveTransferData X E ι
  multData : MultiplicativeTransferData X E ι
  decatData : DecategorificationData X E R

end SymSeq
