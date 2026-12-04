import Binary57.Delta136
import Binary57.ThirtyEnumerator
import Binary57.PlaneCandidates
import Binary57.ScalarSevenPilot
namespace Binary57.Audit
open Binary58 BinaryBasics CodeArithmetic
theorem after136_expanded (d26 : ¬∃ C:Submodule (ZMod 2) (Fin 55→ZMod 2),
    Module.finrank (ZMod 2) C=7 ∧ ∀ x∈C,x≠0 → 26≤hammingNorm x) :
    (∃ C:Submodule (ZMod 2) (Fin 57→ZMod 2),Module.finrank (ZMod 2) C=8 ∧
      ∀ x∈C,x≠0 → 26≤hammingNorm x) ↔
    ∃ E:Submodule (ZMod 2) (Fin 57→ZMod 2),Module.finrank (ZMod 2) E=8 ∧
      (∀ x∈E,x≠0 → 26≤hammingNorm x) ∧ (∀ x:E,2∣hammingNorm x.val) ∧ full E ∧ Function.Injective (column E) ∧
      (let r:=Module.finrank (ZMod 2) (radical E)
       (delta E=112 ∧ r=2) ∨ (delta E=120 ∧ r=0) ∨ (delta E=144 ∧ r=2)) ∧
      (∀ x:E,hammingNorm x.val≤44) ∧ 11≤Binary60.lines E Finset.univ := after136 d26
#check after136
#check after136_expanded
#print axioms Thirty.enumerator
#print axioms Marks.product_identity
#print axioms Chart.small_eliminated
#print axioms triangle_free
#print axioms Marks.graph_small
#print axioms no136
#print axioms after136
#print axioms after136_expanded
#print axioms ScalarSeven.pilot_valid
end Binary57.Audit
