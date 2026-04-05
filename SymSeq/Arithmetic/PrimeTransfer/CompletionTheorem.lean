import SymSeq.Arithmetic.PrimeTransfer.CompletionSymmetry

/-!
# Completion Theorem Interface

This file assembles the completed determinant from substrate and determinant
data and states its basic functorial and zero-set consequences.
-/

namespace SymSeq

def completedDeterminant {X : SeqSEqObject} {E : HPatternExtractor X} {ι : Type _}
  [AddMonoid ι] {R : Type _} [Mul R] [Zero R] {σ : Type _}
    (data : CompletionSubstrateData X E ι R σ) (det : PrimeDeterminantInterface σ R) : σ → R :=
  fun s => data.archFactor s * det.Delta s

theorem completion_functoriality {X : SeqSEqObject} {E : HPatternExtractor X} {ι : Type _}
  [AddMonoid ι] {R : Type _} [Mul R] [Zero R] {σ : Type _}
    (data : CompletionSubstrateData X E ι R σ) (det : PrimeDeterminantInterface σ R)
    (_hpos : PositiveCoreCompletion data)
    (_hinv : InvolutionExtension data)
    (_hdual : SelfDualTestObject data)
    (_hmellin : MellinCompanionRealizesArchFactor data)
    (_hsource : PrimeSourceCompatibility data) :
    ∃ Xi : σ → R, ∀ s : σ, Xi s = completedDeterminant data det s :=
  ⟨completedDeterminant data det, fun _ => rfl⟩

theorem completed_zero_set_equiv_in_strip {X : SeqSEqObject} {E : HPatternExtractor X}
    {ι : Type _} [AddMonoid ι] {R : Type _} [Mul R] [Zero R] {σ : Type _}
    (data : CompletionSubstrateData X E ι R σ) (det : PrimeDeterminantInterface σ R)
    (strip : σ → Prop)
      (hzeroEquiv : ∀ s : σ, strip s → (completedDeterminant data det s = 0 ↔ det.Delta s = 0))
    (s : σ) (hs : strip s) :
    completedDeterminant data det s = 0 ↔ det.Delta s = 0 :=
  hzeroEquiv s hs

theorem completed_zero_symmetry {X : SeqSEqObject} {E : HPatternExtractor X} {ι : Type _}
  [AddMonoid ι] {R : Type _} [Mul R] [Zero R] {σ : Type _}
    (kernel : MultiplicativePrimeKernel X E ι σ)
    (data : CompletionSubstrateData X E ι R σ) (det : PrimeDeterminantInterface σ R)
    (strip : σ → Prop) (reflect : σ → σ)
    (hsymmetry : KernelSymmetryCompatibility kernel data strip reflect)
    (_hstrip : CriticalStripSymmetryHypothesis strip reflect)
    (hdetSymmetry : ∀ s : σ, strip s → det.Delta (reflect s) = det.Delta s)
    (s : σ) (hs : strip s) :
    completedDeterminant data det (reflect s) = completedDeterminant data det s := by
  unfold completedDeterminant
  rcases hsymmetry with ⟨_, harch⟩
  rw [harch s hs, hdetSymmetry s hs]

end SymSeq
