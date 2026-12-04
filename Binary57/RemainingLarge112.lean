import Binary57.NoNine112
import Binary57.Remaining112ThirteenNonzero

namespace Binary57
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical

theorem remaining_large112 (d26:D26) :
    (∃ C:BinaryCode 57,rank C=8 ∧ HasMinDistanceAtLeast C 26) ↔
    ∃ E:BinaryCode 57,rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧ (∀ x:E,2∣wt x.val) ∧
      full E ∧ Function.Injective (column E) ∧ delta E=112 ∧ Module.finrank F (radical E)=2 ∧
      nonsing E=∅ ∧ (∃ D:Chart E 6 2,RemainingAfter36 D) ∧
      (∀ D:Chart E 6 2,RemainingAfter36 D ∧
         (D.nConst=11∨D.nConst=13∨D.nConst=15) ∧ D.markSum≠0) ∧
      (∀ x:E,wt x.val≤42) ∧ 11≤Binary60.lines E Finset.univ :=by
  constructor
  · intro t
    obtain ⟨E,k,d,ev,hf,hi,br,hr,empty,ex,all,cap,b11⟩:=(remaining112_singular d26).mp t
    refine ⟨E,k,d,ev,hf,hi,br,hr,empty,ex,fun D=>?_,cap,b11⟩
    have m: D.nConst=11∨D.nConst=13∨D.nConst=15:=
      (all D).1.2.2.resolve_left (D.no_nine_of_remaining k d ev hf hi br hr empty (all D) cap)
    refine ⟨all D,m,?_⟩
    rcases m with a|a|a
    · exact (all D).1.1.2.2.1 (Or.inl a)
    · exact thirteen_sum_nonzero D k d ev hf hi br hr cap (all D) a
    · exact (all D).1.1.2.2.1 (Or.inr a)
  · rintro ⟨E,k,d,_⟩
    exact ⟨E,k,d⟩

end Binary57
