import SymSeq.Arithmetic.PrimeTransfer.CompletionTheorem

/-!
# RH Reduction from Off-Line Contraction

This file states the final prime-transfer reduction principle: if the relevant
spectrum contracts away from the critical set, then the determinant has no
off-line zeros. In the article narrative, this is the RH-facing endpoint of the
prime-transfer package.
-/

namespace SymSeq

def OffLineContraction {X : SeqSEqObject} {E : HPatternExtractor X} {ι : Type _}
    [AddMonoid ι] {σ : Type _}
    (kernel : MultiplicativePrimeKernel X E ι σ) (offline : σ → Prop) : Prop :=
  ∀ s : σ, offline s → ¬ kernel.spectrumContainsOne s

theorem rh_from_offline_contraction {X : SeqSEqObject} {E : HPatternExtractor X}
    {ι : Type _} [AddMonoid ι] {σ : Type _} {R : Type _} [Zero R]
    (spectralData : PrimeDeterminantSpectralData X E ι σ R)
    (offline : σ → Prop)
    (hoffline : OffLineContraction spectralData.kernel offline)
    (s : σ) (hs : offline s) :
    spectralData.det.Delta s ≠ 0 := by
  intro hzero
  have hspectrum : spectralData.kernel.spectrumContainsOne s :=
    (fredholm_zero_iff_spectrum_contains_one spectralData s).1 hzero
  exact hoffline s hs hspectrum

abbrev RH_from_offline_contraction := @rh_from_offline_contraction

theorem unified_prime_transfer_principle {X : SeqSEqObject} {E : HPatternExtractor X}
    {ι : Type _} [AddMonoid ι] {σ : Type _} {R : Type _} [Mul R] [Zero R]
    (spectralData : PrimeDeterminantSpectralData X E ι σ R)
    (data : CompletionSubstrateData X E ι R σ)
    (strip offline : σ → Prop)
    (hzeroEquiv : ∀ s : σ,
      strip s → (completedDeterminant data spectralData.det s = 0 ↔ spectralData.det.Delta s = 0))
    (hoffline : OffLineContraction spectralData.kernel offline)
    (s : σ) (hstrip : strip s) (hs : offline s) :
    completedDeterminant data spectralData.det s ≠ 0 := by
  intro hcompletedZero
  have hdeltaZero : spectralData.det.Delta s = 0 :=
    (completed_zero_set_equiv_in_strip data spectralData.det strip hzeroEquiv s hstrip).1 hcompletedZero
  exact rh_from_offline_contraction spectralData offline hoffline s hs hdeltaZero

end SymSeq
