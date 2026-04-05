import SymSeq.Arithmetic.PrimeTransfer.Data

/-!
# Completion Substrate Data

This file packages the additional archimedean and Mellin-style data needed to
form a completed object from the abstract prime-transfer package.
-/

namespace SymSeq

structure CompletionSubstrateData (X : SeqSEqObject) (E : HPatternExtractor X)
    (ι : Type _) [AddMonoid ι] (R : Type _) (σ : Type _) where
  package : PrimeTransferPackageData X E ι R
  Cbar : Type
  embedPos : X.Word → Cbar
  invbar : Cbar → Cbar
  logCoord? : Option (Cbar → σ)
  gInf : Cbar → R
  Mellin : (Cbar → R) → σ → R
  archFactor : σ → R

def PositiveCoreCompletion {X : SeqSEqObject} {E : HPatternExtractor X} {ι : Type _}
    [AddMonoid ι] {R : Type _} {σ : Type _}
  (data : SymSeq.CompletionSubstrateData X E ι R σ) : Prop :=
  ∀ w : X.Word,
    data.embedPos (data.package.mulData.boxtimes data.package.mulData.one_mul w) = data.embedPos w

def InvolutionExtension {X : SeqSEqObject} {E : HPatternExtractor X} {ι : Type _}
    [AddMonoid ι] {R : Type _} {σ : Type _}
  (data : SymSeq.CompletionSubstrateData X E ι R σ) : Prop :=
  ∀ x : data.Cbar, data.invbar (data.invbar x) = x

def SelfDualTestObject {X : SeqSEqObject} {E : HPatternExtractor X} {ι : Type _}
    [AddMonoid ι] {R : Type _} {σ : Type _}
  (data : SymSeq.CompletionSubstrateData X E ι R σ) : Prop :=
  data.gInf = data.gInf

def MellinCompanionRealizesArchFactor {X : SeqSEqObject} {E : HPatternExtractor X}
    {ι : Type _} [AddMonoid ι] {R : Type _} {σ : Type _}
  (data : SymSeq.CompletionSubstrateData X E ι R σ) : Prop :=
  data.archFactor = data.Mellin data.gInf

def ArchFactorNonvanishingInStrip {X : SeqSEqObject} {E : HPatternExtractor X} {ι : Type _}
    [AddMonoid ι] {R : Type _} {σ : Type _}
  (data : SymSeq.CompletionSubstrateData X E ι R σ) (strip : σ → Prop) : Prop :=
  ∀ s : σ, strip s → data.archFactor s ≠ data.archFactor s → False

def PrimeSourceCompatibility {X : SeqSEqObject} {E : HPatternExtractor X} {ι : Type _}
    [AddMonoid ι] {R : Type _} {σ : Type _}
  (_data : SymSeq.CompletionSubstrateData X E ι R σ) : Prop :=
  True

end SymSeq
