import Binary57.RemainingLarge112
import Binary57.NoLargeSix

namespace Binary57
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical

theorem remaining_large24 (d26:D26) :
    (∃ C:BinaryCode 57,rank C=8 ∧ HasMinDistanceAtLeast C 26) ↔
    ∃ E:BinaryCode 57,rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧ (∀ x:E,2∣wt x.val) ∧
      full E ∧ Function.Injective (column E) ∧ delta E=112 ∧ Module.finrank F (radical E)=2 ∧
      nonsing E=∅ ∧ Nonempty (Chart E 6 2) ∧
      (∀ D:Chart E 6 2, RemainingAfter36 D ∧ D.markSum≠0 ∧
        ∃ h:ℕ,5≤h ∧ h≤7 ∧ D.nConst=2*h+1 ∧ mass (D.auxG h)=24) ∧
      (∀ x:E,wt x.val≤42) ∧ 11≤Binary60.lines E Finset.univ :=by
  constructor
  · intro t
    obtain ⟨E,k,d,ev,hf,hi,br,hr,empty,⟨D,_⟩,all,cap,b11⟩:=(remaining_large112 d26).mp t
    refine ⟨E,k,d,ev,hf,hi,br,hr,empty,⟨D⟩,fun S=>?_,cap,b11⟩
    obtain ⟨r,m,ns⟩:=all S
    refine ⟨r,ns,?_⟩
    have close (h:ℕ) (a:5≤h) (b:h≤7) (c:S.nConst=2*h+1):
        mass (S.auxG h)=24 :=
      (r.1.2.1.2.2.2.1 h (by omega) b c empty ns).resolve_right
        (S.no_large_six k d ev hf hi br hr empty cap b11 h a b c ns)
    rcases m with m|m|m
    · exact ⟨5,by decide,by decide,m,close 5 (by decide) (by decide) m⟩
    · exact ⟨6,by decide,by decide,m,close 6 (by decide) (by decide) m⟩
    · exact ⟨7,by decide,by decide,m,close 7 (by decide) (by decide) m⟩
  · rintro ⟨E,k,d,_⟩
    exact ⟨E,k,d⟩

end Binary57
