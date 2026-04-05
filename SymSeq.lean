import SymSeq.Foundations.Prelude
import SymSeq.Foundations.Logic
import SymSeq.Foundations.List
import SymSeq.Foundations.Multiset
import SymSeq.Foundations.FiniteWord
import SymSeq.Foundations.Grading
import SymSeq.Foundations.Quotients
import SymSeq.SEq.SymbolicStructure
import SymSeq.SEq.Morphism
import SymSeq.SEq.Category
import SymSeq.SeqSEq.Object
import SymSeq.SeqSEq.Reduction
import SymSeq.SeqSEq.Normalization
import SymSeq.SeqSEq.Category
import SymSeq.Models.ZSym.Alphabet
import SymSeq.Models.ZSym.Semantics
import SymSeq.Models.ZSym.Reduction
import SymSeq.Models.ZSym.Object
import SymSeq.Models.ZSymPrime.PositiveCore
import SymSeq.Models.ZSymPrime.PrimeCores
import SymSeq.Models.ZSymPrime.PrimeResidue
import SymSeq.Models.ZSymPrime.AdditiveKernel
import SymSeq.Models.ZSymPrime.MultiplicativeKernel
import SymSeq.Models.ZSymPrime.Archimedean
import SymSeq.Models.ZSymPrime.CompletedKernel
import SymSeq.Analytic.HeatFlow.PhiCarrierLemmas
import SymSeq.Analytic.HeatFlow.DeBruijnReduction
import SymSeq.Analytic.HeatFlow.Newman
import SymSeq.Analytic.HeatFlow.LambdaSEq
import SymSeq.Analytic.HeatFlow.Scaling
import SymSeq.Analytic.HeatFlow.Endpoint
import SymSeq.Analytic.SharpPair.Basic
import SymSeq.Analytic.SharpPair.Midpoint
import SymSeq.Analytic.SharpPair.TailRigidity
import SymSeq.Analytic.SharpPair.NoSharpLehmer
import SymSeq.Analytic.FourierEdge.ModulatedMeasure
import SymSeq.Analytic.FourierEdge.PairExtraction
import SymSeq.Analytic.FourierEdge.Transport
import SymSeq.Analytic.Barrier.LocalEdgeRigidity
import SymSeq.Analytic.Barrier.EdgePhaseRigidity
import SymSeq.Analytic.Barrier.Assembly
import SymSeq.Analytic.Barrier.Consequences
import SymSeq.Analytic.Barrier.RH
import SymSeq.HPattern.Basic
import SymSeq.HPattern.Extractor
import SymSeq.HPattern.Quotient
import SymSeq.HPattern.Category
import SymSeq.EFU.Basic
import SymSeq.EFU.Decomposition
import SymSeq.EFU.CanonicalZSym
import SymSeq.Series.Coefficients
import SymSeq.Series.PatternSeries
import SymSeq.Series.AssemblySeries
import SymSeq.Transfer.Kernel
import SymSeq.Transfer.Factorization
import SymSeq.Transfer.Moments
import SymSeq.Transfer.SpectralControl
import SymSeq.Arithmetic.PrimeTransfer.Data
import SymSeq.Arithmetic.PrimeTransfer.Axioms
import SymSeq.Arithmetic.PrimeTransfer.Residue
import SymSeq.Arithmetic.PrimeTransfer.Shells
import SymSeq.Arithmetic.PrimeTransfer.Additive
import SymSeq.Arithmetic.PrimeTransfer.Multiplicative
import SymSeq.Arithmetic.PrimeTransfer.CompletionData
import SymSeq.Arithmetic.PrimeTransfer.CompletionSymmetry
import SymSeq.Arithmetic.PrimeTransfer.CompletionTheorem
import SymSeq.Arithmetic.PrimeTransfer.RHReduction

/-!
# SymSeq Main Aggregator

This file is the umbrella import for the project. It re-exports the symbolic,
analytic, transfer, and prime-transfer layers so downstream developments can
open the full `SymSeq` workspace from a single module.

## Role in the project

For article writing, this file is the shortest index of the project’s public
module layout.
-/

namespace SymSeq

end SymSeq
