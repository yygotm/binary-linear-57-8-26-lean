import Binary57.GoodSet
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C:BinaryCode 57}

theorem good_or_bad (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (top:∀ x:C,wt x.val≤44) (p:Fin 57) (m:p∈nonsing C) :
    Exceptional p (rep C p) ∨ Good p (rep C p) := by
  have a := Finset.mem_filter.mp m
  exact pair_at_mark hk hd ev hf hi top p (rep C p) (rep_at (Finset.mem_filter.mp a.1).2) a.2

theorem good_almost (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (top:∀ x:C,wt x.val≤44) :
    (nonsing C).card≤(goods C).card+1 := by
  let P (i:Fin 57):Prop:=Good i (rep C i)
  have eq:=Finset.card_filter_add_card_filter_not (s:=nonsing C) (p:=P)
  have cap : ((nonsing C).filter (fun i => ¬P i)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro p hp j hj
    obtain ⟨mp,np⟩:=Finset.mem_filter.mp hp
    obtain ⟨mj,nj⟩:=Finset.mem_filter.mp hj
    exact (exception_unique hd ((good_or_bad hk hd ev hf hi top p mp).resolve_right np)
      ((good_or_bad hk hd ev hf hi top j mj).resolve_right nj)).1
  have e:=good_card hi
  change (goods C).card=((nonsing C).filter P).card at e; omega

theorem good_all (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (top:∀ x:C,wt x.val≤44) (no:∀ x:C,wt x.val≠44) :
    (goods C).card=(nonsing C).card := by
  rw [good_card hi]
  congr 1; apply Finset.filter_true_of_mem
  intro p m
  apply (good_or_bad hk hd ev hf hi top p m).resolve_left
  rintro ⟨_,e,_,ew,_⟩; exact no e ew
end Binary57.Marks
