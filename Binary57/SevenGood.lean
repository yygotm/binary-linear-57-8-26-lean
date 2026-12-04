import Binary57.RamseyEightDegree0
import Binary57.RamseyEightDegree1
import Binary57.RamseyEightDegree2
import Binary57.RamseyEightDegree3
import Binary57.RamseyEightDegree4
import Binary57.RamseyEightDegree5
import Binary57.RamseyEightDegree6
import Binary57.RamseyEightDegree7
import Binary57.EightPatternLaw
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic RamseyEight
open scoped Classical
set_option maxRecDepth 8192
variable {C : BinaryCode 57}

private theorem degree_unsat (d : V) : (formula rows d).Unsat := by
  fin_cases d
  · exact degree0_impossible
  · exact degree1_impossible
  · exact degree2_impossible
  · exact degree3_impossible
  · exact degree4_impossible
  · exact degree5_impossible
  · exact degree6_impossible
  · exact degree7_impossible

theorem eight_good_frame (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (br : delta C=120) (hr : Module.finrank F (radical C)=0)
    (k : (nonsing C).card=8) (g8 : (goods C).card=8) : Nonempty (StarFrame C) := by
  by_contra no
  let e : V ≃ (goods C) := (Fintype.equivFinOfCardEq (show Fintype.card (goods C)=8 by simpa using g8)).symm
  let g (i j:V) := decide (dot (e i).val.val (e j).val.val=0)
  obtain ⟨f,d,inj,pins⟩:=label g
  let v (i:V):C := (e (f i)).val
  let A (i j:V):=g (f i) (f j)
  have vinj : Function.Injective v := Subtype.val_injective.comp (e.injective.comp inj)
  have sy (i j:V) : A i j=A j i := by dsimp only [A,g]; rw [dot_comm]
  have patterns : ∀ p∈rows,p.holds A := fun p m=>eight_pattern_law hk hd ev hf hi br hr k v vinj
    (fun i=>(e (f i)).property) no p (distinct_rows p m)
  have sat := satisfies rows d A sy patterns pins
  have unsat := degree_unsat d (decode A)
  rw [unsat] at sat; contradiction

 
theorem elliptic_seven_good (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (br : delta C=120) (hr : Module.finrank F (radical C)=0) (top : ∀ x:C,wt x.val≤44) :
    (nonsing C).card=8 ∧ (goods C).card=7 := by
  have k:=elliptic_eight_marks hk hd ev hf hi br hr top
  have lower:=good_almost hk hd ev hf hi top
  have upper : (goods C).card ≤ (nonsing C).card := by
    rw [good_card hi]; exact Finset.card_filter_le _ _
  have exclude (h:(goods C).card=8) : False := by
    obtain ⟨A⟩:=eight_good_frame hk hd ev hf hi br hr k h
    have cap:=A.seven_with_frame hk hd ev hf hi br hr k; omega
  refine ⟨k,?_⟩
  by_contra ne
  apply exclude
  omega
end Binary57.Marks
