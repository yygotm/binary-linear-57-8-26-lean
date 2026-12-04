import Binary57.GraphCapacity
import Binary57.GoodCount
import Binary57.DoubleFinal
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192

theorem no136 {C:BinaryCode 57} (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0)
    (top:∀ x:C,wt x.val≤44) : delta C≠136 := by
  intro branch
  let S:=goods C
  have g : ∀ x∈S,GoodWord x := fun _ m => in_goods m
  have small:=graph_small hk ev hr S g (max_degree hk hd ev hi hr S g)
  have a:=good_almost hk hd ev hf hi top
  change (nonsing C).card≤S.card+1 at a
  have no (x:C) : wt x.val≠44 := fun eq => by have big:=many_136 hk hd ev hf hi branch hr x eq; omega
  have all : S.card=(nonsing C).card := good_all hk hd ev hf hi top no
  have many:=min_marks_136 hk hd ev hf hi branch hr
  have pos : S.Nonempty := Finset.card_pos.mp (by omega)
  have upper:=edge_capacity hk hd ev hi hr S g pos
  have lower:=edge_floor hk ev hr S g
  rw [singular_136 hk ev hf hi branch hr,←all] at upper
  have cases : S.card=21 ∨ S.card=22 := by omega
  rcases cases with eq|eq <;> rw [eq] at upper lower <;> norm_num at upper lower <;> omega

 
theorem after136 (d26:Binary58.NoCode 55 7 26) :
    (∃ C:BinaryCode 57,rank C=8 ∧ HasMinDistanceAtLeast C 26) ↔
    ∃ E:BinaryCode 57,rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧ (∀ x:E,2∣wt x.val) ∧
      full E ∧ Function.Injective (column E) ∧
      (let r:=Module.finrank F (radical E)
       (delta E=112 ∧ r=2) ∨ (delta E=120 ∧ r=0) ∨ (delta E=144 ∧ r=2)) ∧
      (∀ x:E,wt x.val≤44) ∧ 11≤Binary60.lines E Finset.univ := by
  constructor
  · intro ex; obtain ⟨C,k,d,ev,hf,hi,br,top,lines⟩:=(stageThree d26).mp ex
    refine ⟨C,k,d,ev,hf,hi,?_,top,lines⟩
    rcases br with a|b|c|e
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact (no136 k d ev hf hi c.2 top c.1).elim
    · exact Or.inr (Or.inr e)
  · rintro ⟨C,h,d,_⟩; exact ⟨C,h,d⟩
end Binary57
