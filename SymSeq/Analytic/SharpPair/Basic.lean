import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Tendsto
import SymSeq.Analytic.HeatFlow.Scaling

/-!
# Sharp-Pair Basic Objects

This file defines the abstract sharp critical sequence and its one-sided
counting profile. These are the base objects for the later midpoint,
tail-rigidity, and no-sharp-Lehmer reductions.
-/

namespace SymSeq

open Filter

structure OneSidedCountingProfile where
  leftCountingFunction : ℕ → ℝ → ℝ
  rightCountingFunction : ℕ → ℝ → ℝ

structure SharpCriticalSequence where
  sharpPairIndex : ℕ → ℕ
  deformationParameter : ℕ → ℝ
  centralGap : ℕ → ℝ
  midpointDefect : ℕ → ℝ
  oneSidedCountingProfile : OneSidedCountingProfile
  centralGap_pos : ∀ n, 0 < centralGap n

namespace SharpCriticalSequence

def pairIndex (seq : SharpCriticalSequence) : ℕ → ℕ :=
  seq.sharpPairIndex

def deformation (seq : SharpCriticalSequence) : ℕ → ℝ :=
  seq.deformationParameter

def gap (seq : SharpCriticalSequence) : ℕ → ℝ :=
  seq.centralGap

def sigma (seq : SharpCriticalSequence) : ℕ → ℝ :=
  seq.midpointDefect

def leftCounting (seq : SharpCriticalSequence) : ℕ → ℝ → ℝ :=
  seq.oneSidedCountingProfile.leftCountingFunction

def rightCounting (seq : SharpCriticalSequence) : ℕ → ℝ → ℝ :=
  seq.oneSidedCountingProfile.rightCountingFunction

theorem gap_pos (seq : SharpCriticalSequence) (n : ℕ) : 0 < seq.gap n :=
  seq.centralGap_pos n

end SharpCriticalSequence

structure ArithmeticSideProfile (seq : SharpCriticalSequence) where
  leftProfile : ℕ → ℕ → ℝ
  rightProfile : ℕ → ℕ → ℝ
  referenceStep : ℝ
  leftArithmetic : ∀ n m, leftProfile n (m + 1) - leftProfile n m = referenceStep
  rightArithmetic : ∀ n m, rightProfile n (m + 1) - rightProfile n m = referenceStep

structure SharpCriticalAsymptotics (seq : SharpCriticalSequence) (Λ : ℝ) : Prop where
  deformation_strictAnti : StrictAnti seq.deformation
  deformation_tendsto : Tendsto seq.deformation atTop (nhds Λ)
  gap_tendsto_zero : Tendsto seq.gap atTop (nhds 0)
  sigma_tendsto_zero : Tendsto seq.sigma atTop (nhds 0)

structure LocalArithmeticAsymptotics {seq : SharpCriticalSequence}
    (profile : ArithmeticSideProfile seq) : Prop where
  left_tendsto : ∀ m : ℕ,
    Tendsto (fun n => profile.leftProfile n m) atTop (nhds (m : ℝ))
  right_tendsto : ∀ m : ℕ,
    Tendsto (fun n => profile.rightProfile n m) atTop (nhds (m : ℝ))

structure SharpCriticalPairData (Λ : ℝ) where
  sharpSequence : SharpCriticalSequence
  arithmeticProfile : ArithmeticSideProfile sharpSequence
  sharpAsymptotics : SharpCriticalAsymptotics sharpSequence Λ
  localArithmeticProfile : LocalArithmeticAsymptotics arithmeticProfile

namespace SharpCriticalPairData

def seq {Λ : ℝ} (pair : SharpCriticalPairData Λ) : SharpCriticalSequence :=
  pair.sharpSequence

def profile {Λ : ℝ} (pair : SharpCriticalPairData Λ) : ArithmeticSideProfile pair.seq :=
  pair.arithmeticProfile

def asymptotics {Λ : ℝ} (pair : SharpCriticalPairData Λ) : SharpCriticalAsymptotics pair.seq Λ :=
  pair.sharpAsymptotics

def localArithmetic {Λ : ℝ} (pair : SharpCriticalPairData Λ) : LocalArithmeticAsymptotics pair.profile :=
  pair.localArithmeticProfile

end SharpCriticalPairData

structure CenterScaleData (seq : SharpCriticalSequence) where
  centerPoint : ℕ → ℝ
  meanSpacingScale : ℕ → ℝ
  normalizedCollapsingParameter : ℕ → ℝ
  centerPoint_eq_deformation : ∀ n, centerPoint n = seq.deformation n
  meanSpacingScale_pos : ∀ n, 0 < meanSpacingScale n
  normalizedCollapsingParameter_def :
    ∀ n, normalizedCollapsingParameter n = seq.gap n * meanSpacingScale n

structure RescaledLocalProfile (seq : SharpCriticalSequence)
    (scale : CenterScaleData seq) where
  profileValue : ℕ → ℝ → ℝ
  normalized_at_zero : ∀ n, profileValue n 0 = 1

noncomputable def pinched_lattice_profile (δ u : ℝ) : ℝ :=
  (1 - 4 * u ^ 2 / δ ^ 2) * (Real.sin (Real.pi * u) / (Real.pi * u))

structure StrongLehmerData (Λ : ℝ) extends SharpCriticalPairData Λ where
  centerScale : CenterScaleData sharpSequence
  rescaledProfile : RescaledLocalProfile sharpSequence centerScale
  normalizedCollapsing_tendsto_zero :
    Tendsto centerScale.normalizedCollapsingParameter atTop (nhds 0)

namespace StrongLehmerData

def seq {Λ : ℝ} (pair : StrongLehmerData Λ) : SharpCriticalSequence :=
  pair.sharpSequence

def profile {Λ : ℝ} (pair : StrongLehmerData Λ) : ArithmeticSideProfile pair.seq :=
  pair.arithmeticProfile

def asymptotics {Λ : ℝ} (pair : StrongLehmerData Λ) : SharpCriticalAsymptotics pair.seq Λ :=
  pair.sharpAsymptotics

def localArithmetic {Λ : ℝ} (pair : StrongLehmerData Λ) : LocalArithmeticAsymptotics pair.profile :=
  pair.localArithmeticProfile

end StrongLehmerData

def oneSidedCountingDifference (seq : SharpCriticalSequence) (n : ℕ) (t : ℝ) : ℝ :=
  seq.leftCounting n t - seq.rightCounting n t

def sharp_profile {seq : SharpCriticalSequence} (profile : ArithmeticSideProfile seq) : ℕ → ℕ → ℝ :=
  fun n m => profile.leftProfile n m + profile.rightProfile n m

theorem sharp_critical_pair_has_expected_asymptotics {Λ : ℝ}
    (pair : SharpCriticalPairData Λ) :
    SharpCriticalAsymptotics pair.seq Λ :=
  pair.asymptotics

theorem local_profile_becomes_arithmetic {Λ : ℝ}
    (pair : SharpCriticalPairData Λ) :
    LocalArithmeticAsymptotics pair.profile :=
  pair.localArithmetic

theorem strong_lehmer_data_has_expected_asymptotics {Λ : ℝ}
    (pair : StrongLehmerData Λ) :
    SharpCriticalAsymptotics pair.seq Λ :=
  pair.asymptotics

theorem strong_lehmer_data_has_arithmetic_profile {Λ : ℝ}
    (pair : StrongLehmerData Λ) :
    LocalArithmeticAsymptotics pair.profile :=
  pair.localArithmetic

theorem strong_lehmer_center_point_eq_deformation {Λ : ℝ}
    (pair : StrongLehmerData Λ) (n : ℕ) :
    pair.centerScale.centerPoint n = pair.seq.deformation n :=
  pair.centerScale.centerPoint_eq_deformation n

theorem strong_lehmer_normalized_gap_formula {Λ : ℝ}
    (pair : StrongLehmerData Λ) (n : ℕ) :
    pair.centerScale.normalizedCollapsingParameter n =
      pair.seq.gap n * pair.centerScale.meanSpacingScale n :=
  pair.centerScale.normalizedCollapsingParameter_def n

theorem strong_lehmer_normalized_gap_tends_to_zero {Λ : ℝ}
    (pair : StrongLehmerData Λ) :
    Tendsto pair.centerScale.normalizedCollapsingParameter atTop (nhds 0) :=
  pair.normalizedCollapsing_tendsto_zero

end SymSeq
