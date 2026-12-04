import Binary57.RemainingAfter36
import Binary57.AuditStage26
import Binary57.ThirteenFortyEmbedding
import Binary57.EightAuxEvaluation
import Binary57.SixAuxEvaluation
import Binary57.NineOneAggregatePruned
import Binary57.JointPricePilot

namespace Binary57.Audit
open Binary58 BinaryBasics CodeArithmetic Marks

theorem after36_expanded
    (d26:¬∃ C:Submodule (ZMod 2) (Fin 55→ZMod 2),
      Module.finrank (ZMod 2) C=7 ∧ ∀ x∈C,x≠0→26≤hammingNorm x) :
    (∃ C:Submodule (ZMod 2) (Fin 57→ZMod 2),Module.finrank (ZMod 2) C=8 ∧
      ∀ x∈C,x≠0→26≤hammingNorm x) ↔
    ∃ E:Submodule (ZMod 2) (Fin 57→ZMod 2),Module.finrank (ZMod 2) E=8 ∧
      (∀ x∈E,x≠0→26≤hammingNorm x) ∧ (∀ x:E,2∣hammingNorm x.val) ∧ full E ∧
      Function.Injective (column E) ∧ delta E=112 ∧ Module.finrank (ZMod 2) (radical E)=2 ∧
      (∃ D:Chart E 6 2,RemainingAfter36 D) ∧ (∀ D:Chart E 6 2,RemainingAfter36 D) ∧
      (∀ x:E,hammingNorm x.val≤42) ∧ 11≤Binary60.lines E Finset.univ :=
  remaining112_after36 d26

#check remaining112_after36
#check after36_expanded
#print axioms Chart.no_thirteen_zero_36
#print axioms Chart.thirteen_forty_embedding
#print axioms Chart.mark_sum_membership
#print axioms Chart.eight_aux_embedding
#print axioms Chart.six_aux_embedding
#print axioms NineOneAggregate.checkedSpectrum_complete
#print axioms LocalPrices.JointCheck.pilotChecked
#print axioms LocalPrices.JointCheck.badFloorRejected
#print axioms after36_expanded

end Binary57.Audit
