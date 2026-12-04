import Binary57.FiveEnergy
import Binary57.Delta136
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
theorem no144 {C:BinaryCode 57} (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (top:∀ x:C,wt x.val≤44) : delta C≠144 := by
  intro br; obtain ⟨D⟩:=exists_chart (q:=6) hk hr (by decide)
  exact D.five_impossible hk hd ev hf hi br hr (D.hyper_only_five hk hd ev hf hi br hr top) top

theorem afterHyperbolic (d26:Binary58.NoCode 55 7 26) :
    (∃ C:BinaryCode 57,rank C=8 ∧ HasMinDistanceAtLeast C 26) ↔
    ∃ E:BinaryCode 57,rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧ (∀ x:E,2∣wt x.val) ∧
      full E ∧ Function.Injective (column E) ∧
      (let r:=Module.finrank F (radical E)
       (delta E=112 ∧ r=2) ∨ (delta E=120 ∧ r=0)) ∧
      (∀ x:E,wt x.val≤44) ∧ 11≤Binary60.lines E Finset.univ := by
  constructor
  · intro ex; obtain ⟨C,k,d,ev,hf,hi,br,top,lines⟩:=(after136 d26).mp ex
    refine ⟨C,k,d,ev,hf,hi,?_,top,lines⟩
    rcases br with a|b|c
    · exact Or.inl a
    · exact Or.inr b
    · exact (no144 k d ev hf hi c.2 top c.1).elim
  · rintro ⟨C,h,d,_⟩; exact ⟨C,h,d⟩
end Binary57
