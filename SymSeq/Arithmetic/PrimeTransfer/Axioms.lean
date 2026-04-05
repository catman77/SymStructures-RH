import SymSeq.Arithmetic.PrimeTransfer.Data

/-!
# Prime-Transfer Axioms

This file formalizes the predicate-level assumptions used by the abstract
prime-transfer package: conservative enrichment, prime completeness, uniqueness
of prime factor data, faithful residues, shell realizability, and transfer
presentation hypotheses.
-/

namespace SymSeq

def ConservativeArithmeticEnrichment {X : SeqSEqObject} (mulData : MulLayerData X) : Prop :=
  (∀ w : X.Word, mulData.boxtimes mulData.one_mul w = w) ∧
  ∀ w : X.Word, mulData.boxtimes w mulData.one_mul = w

def PrimeComplete {X : SeqSEqObject} (mulData : MulLayerData X)
    (primeData : PrimeCoreData X) : Prop :=
  ∀ w : X.Word, w = mulData.one_mul ∨ ∃ p : X.Word, primeData.P p

def HUFD {X : SeqSEqObject} (mulData : MulLayerData X)
    (primeData : PrimeCoreData X) : Prop :=
  ∀ p q : X.Word, primeData.P p → primeData.P q → mulData.nu p = mulData.nu q → p = q

def FaithfulPrimeResidue {X : SeqSEqObject} (primeData : PrimeCoreData X)
    (residueData : PrimeResidueData X primeData) : Prop :=
  ∀ w p q : X.Word, residueData.rhoP w = some p → residueData.rhoP w = some q → p = q

def ShellRealizability {X : SeqSEqObject} (primeData : PrimeCoreData X)
    (shellData : ShellData X primeData) : Prop :=
  ∀ p q : X.Word, primeData.P p → primeData.P q → ∃ w : X.Word, shellData.TwoPrime p q w

def HasAdditiveTransferPresentation {X : SeqSEqObject} {E : HPatternExtractor X} {ι : Type _}
    [AddMonoid ι] (data : AdditiveTransferData X E ι) : Prop :=
  Nonempty data.Kplus.State

def HasMultiplicativeTraceClassPresentation {X : SeqSEqObject} {E : HPatternExtractor X}
    {ι : Type _} [AddMonoid ι] (data : MultiplicativeTransferData X E ι) : Prop :=
  ∀ n : Nat, Nonempty (data.Ktimes n).State

end SymSeq
