import SymSeq.Analytic.FourierEdge.ModulatedMeasure

/-!
# Fourier-Edge Pair Extraction

This file packages the decomposition of a modulated measure into a sharp-pair
part and a background part. It is the formal extraction layer immediately above
the raw modulated-measure definitions.
-/

namespace SymSeq

structure PairExtractionData (ω : ModulatedMeasure) where
  pairPart : ModulatedMeasure
  backgroundPart : ModulatedMeasure
  decomposition : ∀ ξ,
    modulated_measure_total ω ξ =
      modulated_measure_total pairPart ξ + modulated_measure_total backgroundPart ξ

def pair_extraction {ω : ModulatedMeasure} (data : PairExtractionData ω) :
    ModulatedMeasure × ModulatedMeasure :=
  (data.pairPart, data.backgroundPart)

theorem pair_extraction_decomposition {ω : ModulatedMeasure}
    (data : PairExtractionData ω) :
    ∀ ξ,
      modulated_measure_total ω ξ =
        modulated_measure_total (pair_extraction data).1 ξ +
        modulated_measure_total (pair_extraction data).2 ξ :=
  data.decomposition

end SymSeq
