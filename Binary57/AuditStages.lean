import Binary57.Audit
import Binary57.DoubleFinal
import Binary57.SupportConclusions
namespace Binary57.Audit
open BinaryBasics CodeArithmetic

 

theorem stageThree_expanded (d26 : ¬∃ C : Submodule (ZMod 2) (Fin 55 → ZMod 2),
    Module.finrank (ZMod 2) C=7 ∧ ∀ x∈C,x≠0 → 26≤hammingNorm x) :
    (∃ C : Submodule (ZMod 2) (Fin 57 → ZMod 2),Module.finrank (ZMod 2) C=8 ∧
      ∀ x∈C,x≠0 → 26≤hammingNorm x) ↔
    ∃ E : Submodule (ZMod 2) (Fin 57 → ZMod 2),Module.finrank (ZMod 2) E=8 ∧
      (∀ x∈E,x≠0 → 26≤hammingNorm x) ∧ (∀ x : E,2∣hammingNorm x.val) ∧
      full E ∧ Function.Injective (column E) ∧
      (let r:=Module.finrank (ZMod 2) (radical E)
       (delta E=112 ∧ r=2) ∨ (delta E=120 ∧ r=0) ∨ (delta E=136 ∧ r=0) ∨ (delta E=144 ∧ r=2)) ∧
      (∀ x:E,hammingNorm x.val≤44) ∧ 11≤Binary60.lines E Finset.univ := stageThree d26

#check stageThree
#check stageThree_expanded
#print axioms raw_moments
#print axioms shifted_nonzero
#print axioms pair_moments
#print axioms local_inequality
#print axioms weight_le_fortyeight
#print axioms eleven_lines
#print axioms fourth_polarization
#print axioms Symplectic.layer_coordinates
#print axioms Symplectic.gram6_plane
#print axioms Symplectic.gram8_lower
#print axioms Symplectic.rank_four_layer
#print axioms Symplectic.eight_layers
#print axioms Symplectic.six_layers
#print axioms Symplectic.rank4_layers
#print axioms FiveFrame.nonsingular_support
#print axioms six_support
#print axioms balanced_impossible
#print axioms afterBalanced
#print axioms Cost.all_certified
#print axioms Cost.nine_model_obstruction
#print axioms weight_le_fortyfour
#print axioms FiveFrame.single_peak_impossible
#print axioms FiveFrame.Family.impossible
#print axioms elliptic_impossible
#print axioms stageThree
#print axioms stageThree_expanded
end Binary57.Audit
