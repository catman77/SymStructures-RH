import SymSeq.Arithmetic.PrimeTransfer.Axioms

/-!
# Multiplicative Prime-Transfer Channel

This file defines the multiplicative kernel objects and their determinant-side
interfaces. It is the multiplicative companion to the additive sector channel.
-/

namespace SymSeq

def listProduct {R : Type _} [Monoid R] : List R → R
  | [] => 1
  | x :: xs => x * listProduct xs

structure MultiplicativePrimeKernel (X : SeqSEqObject) (E : HPatternExtractor X)
    (ι : Type _) [AddMonoid ι] (σ : Type _) where
  data : MultiplicativeTransferData X E ι
  parameterIndex : σ → Nat
  spectrumContainsOne : σ → Prop

structure PrimeDeterminantInterface (σ : Type _) (R : Type _) [Zero R] where
  Delta : σ → R
  Analytic : Prop
  analytic : Analytic

def determinantOfKernel {σ : Type _} {R : Type _} [Zero R]
    (det : PrimeDeterminantInterface σ R) : σ → R :=
  det.Delta

structure PrimeDeterminantSpectralData (X : SeqSEqObject) (E : HPatternExtractor X)
    (ι : Type _) [AddMonoid ι] (σ : Type _) (R : Type _) [Zero R] where
  kernel : MultiplicativePrimeKernel X E ι σ
  det : PrimeDeterminantInterface σ R
  zero_iff_spectral : ∀ s : σ, det.Delta s = 0 ↔ kernel.spectrumContainsOne s

structure PrimeSeparatedEulerFactorizationData (σ : Type _) (R : Type _)
    [Monoid R] [Zero R] where
  det : PrimeDeterminantInterface σ R
  eulerFactors : σ → List R
  factorization : ∀ s : σ, det.Delta s = listProduct (eulerFactors s)

theorem prime_determinant_analytic {X : SeqSEqObject} {E : HPatternExtractor X}
    {ι : Type _} [AddMonoid ι] {σ : Type _} {R : Type _} [Zero R]
    (kernel : MultiplicativePrimeKernel X E ι σ)
    (_htrace : HasMultiplicativeTraceClassPresentation kernel.data)
    (spectralData : PrimeDeterminantSpectralData X E ι σ R) :
  spectralData.det.Analytic :=
  spectralData.det.analytic

theorem fredholm_zero_iff_spectrum_contains_one {X : SeqSEqObject} {E : HPatternExtractor X}
    {ι : Type _} [AddMonoid ι] {σ : Type _} {R : Type _} [Zero R]
    (spectralData : PrimeDeterminantSpectralData X E ι σ R) (s : σ) :
    spectralData.det.Delta s = 0 ↔ spectralData.kernel.spectrumContainsOne s :=
  spectralData.zero_iff_spectral s

theorem prime_determinant_zero_iff_spectral_one {X : SeqSEqObject} {E : HPatternExtractor X}
    {ι : Type _} [AddMonoid ι] {σ : Type _} {R : Type _} [Zero R]
    (spectralData : PrimeDeterminantSpectralData X E ι σ R) (s : σ) :
    spectralData.det.Delta s = 0 ↔ spectralData.kernel.spectrumContainsOne s :=
  fredholm_zero_iff_spectrum_contains_one spectralData s

theorem prime_separated_euler_factorization {σ : Type _} {R : Type _} [Monoid R] [Zero R]
    (factorizationData : PrimeSeparatedEulerFactorizationData σ R) (s : σ) :
    factorizationData.det.Delta s = listProduct (factorizationData.eulerFactors s) :=
  factorizationData.factorization s

end SymSeq
