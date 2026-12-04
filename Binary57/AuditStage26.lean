import Binary57.Remaining112
import Binary57.AuditEllipticPlane
import Binary57.Control
import Binary57.NineOneCubic
import Binary57.NineOneModeTable
import Binary57.NineOneModePilot
import Binary57.NormalizedPairWalsh
import Binary57.OffRadScore
import Binary57.ThirteenTranslatedMeaning
import Binary57.Rank36FastCalibration
namespace Binary57.Audit
open Binary58 BinaryBasics CodeArithmetic Marks

theorem residual_expanded
    (d26:¬∃ C:Submodule (ZMod 2) (Fin 55→ZMod 2),
      Module.finrank (ZMod 2) C=7 ∧ ∀ x∈C,x≠0 → 26≤hammingNorm x) :
    (∃ C:Submodule (ZMod 2) (Fin 57→ZMod 2),Module.finrank (ZMod 2) C=8 ∧
      ∀ x∈C,x≠0 → 26≤hammingNorm x) ↔
    ∃ E:Submodule (ZMod 2) (Fin 57→ZMod 2),Module.finrank (ZMod 2) E=8 ∧
      (∀ x∈E,x≠0 → 26≤hammingNorm x) ∧ (∀ x:E,2∣hammingNorm x.val) ∧ full E ∧
      Function.Injective (column E) ∧ delta E=112 ∧ Module.finrank (ZMod 2) (radical E)=2 ∧
      (∃ D:Chart E 6 2,Remaining112 D) ∧ (∀ D:Chart E 6 2,Remaining112 D) ∧
      (∀ x:E,hammingNorm x.val≤42) ∧ 11≤Binary60.lines E Finset.univ :=
  remaining112_reduction d26

#check remaining112_reduction
#check residual_expanded
#print axioms Chart.no_elliptic_five
#print axioms Chart.no_elliptic_seven
#print axioms Chart.no_nine_many
#print axioms Chart.no_nine_two
#print axioms Chart.large_cap42
#print axioms Chart.OneProjection.outside_quadratic
#print axioms NineOneModes.exclusions
#print axioms NineOneModes.perturbedMode
#print axioms LocalPrices.no_rank36_small
#print axioms LocalPrices.Fifteen36.no_fifteen36
#print axioms LocalPrices.normalized_pair_range
#print axioms Chart.eight_score_chart
#print axioms LocalPrices.ThirteenTranslated.no_translated_model
#print axioms LocalPrices.rank36_bad_price
#print axioms remaining112_reduction
#print axioms residual_expanded
#check Control.not_noCode58
#print axioms Control.not_noCode58
end Binary57.Audit
