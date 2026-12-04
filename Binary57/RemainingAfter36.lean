import Binary57.Remaining112
import Binary57.ThirteenZero36Close
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical
set_option maxRecDepth 8192

def RemainingAfter36 {C:BinaryCode 57} (D:Chart C 6 2) : Prop :=
  Remaining112 D ∧ (D.nConst=13→D.markSum=0→mass (D.auxG 6)=40)

 

theorem remaining112_after36 (d26:D26) :
    (∃ C:BinaryCode 57,rank C=8 ∧ HasMinDistanceAtLeast C 26) ↔
    ∃ E:BinaryCode 57,rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧ (∀ x:E,2∣wt x.val) ∧
      full E ∧ Function.Injective (column E) ∧ delta E=112 ∧ Module.finrank F (radical E)=2 ∧
      (∃ D:Chart E 6 2,RemainingAfter36 D) ∧
      (∀ D:Chart E 6 2,RemainingAfter36 D) ∧
      (∀ x:E,wt x.val≤42) ∧ 11≤Binary60.lines E Finset.univ := by
  constructor
  · intro ex
    obtain ⟨E,k,d,ev,hf,hi,b,r,⟨D,_⟩,restr,w,t⟩:=(remaining112_reduction d26).mp ex
    have all (S:Chart E 6 2):RemainingAfter36 S:=by
      have h:=restr S
      refine ⟨h,fun m zero=>?_⟩
      have empty:nonsing E=∅:=by
        by_contra j
        have c:=h.1.2.1 (Finset.nonempty_iff_ne_empty.mpr j)
        omega
      have options:=h.2.1.2.2.2.2 m zero
      exact options.resolve_left (S.no_thirteen_zero_36 k d ev hf hi b r empty m zero)
    exact ⟨E,k,d,ev,hf,hi,b,r,⟨D,all D⟩,all,w,t⟩
  · rintro ⟨E,k,d,_⟩
    exact ⟨E,k,d⟩
end Binary57
