import SymSeq.Arithmetic.PrimeTransfer.CompletionData
import SymSeq.Arithmetic.PrimeTransfer.Multiplicative

/-!
# Completion Symmetry Hypotheses

This file isolates the strip-symmetry and kernel-compatibility assumptions used
to compare the completed determinant with its reflected counterpart.
-/

namespace SymSeq

def CriticalStripSymmetryHypothesis {σ : Type _} (strip : σ → Prop) (reflect : σ → σ) : Prop :=
  ∀ s : σ, strip s → strip (reflect s)

def KernelSymmetryCompatibility {X : SeqSEqObject} {E : HPatternExtractor X} {ι : Type _}
    [AddMonoid ι] {R : Type _} {σ : Type _}
    (kernel : MultiplicativePrimeKernel X E ι σ)
    (data : CompletionSubstrateData X E ι R σ)
    (strip : σ → Prop) (reflect : σ → σ) : Prop :=
  (∀ s : σ, strip s → kernel.spectrumContainsOne s → kernel.spectrumContainsOne (reflect s)) ∧
    ∀ s : σ, strip s → data.archFactor (reflect s) = data.archFactor s

end SymSeq
