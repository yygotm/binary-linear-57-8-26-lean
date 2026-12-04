import Binary57.RemainingAfter36
import Binary57.NoNineOne
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical
set_option maxRecDepth 8192

 

theorem remaining112_singular (d26:D26) :
    (∃ C:BinaryCode 57,rank C=8 ∧ HasMinDistanceAtLeast C 26) ↔
    ∃ E:BinaryCode 57,rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧ (∀ x:E,2∣wt x.val) ∧
      full E ∧ Function.Injective (column E) ∧ delta E=112 ∧ Module.finrank F (radical E)=2 ∧
      nonsing E=∅ ∧ (∃ D:Chart E 6 2,RemainingAfter36 D) ∧
      (∀ D:Chart E 6 2,RemainingAfter36 D) ∧
      (∀ x:E,wt x.val≤42) ∧ 11≤Binary60.lines E Finset.univ := by
  constructor
  · intro h
    obtain ⟨E,rk,hd,ev,hf,hi,delta,rad,⟨D,R⟩,every,w,B⟩:=(remaining112_after36 d26).mp h
    have z:nonsing E=∅:=by
      by_contra! non
      have m:=R.1.1.2.1 non
      have ub:=R.1.2.1.2.1
      have lb:=Finset.card_pos.mpr non
      exact D.no_nine_one rk hd ev hf hi delta rad m (by omega) (fun x=>(w x).trans (by decide)) B
    exact ⟨E,rk,hd,ev,hf,hi,delta,rad,z,⟨D,R⟩,every,w,B⟩
  · rintro ⟨E,rk,hd,_⟩
    exact ⟨E,rk,hd⟩

end Binary57
