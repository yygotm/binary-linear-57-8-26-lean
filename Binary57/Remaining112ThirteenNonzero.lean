import Binary57.RemainingAfter36
import Binary57.ThirteenFortyPairedModels
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

 

theorem thirteen_sum_nonzero {E:BinaryCode 57} (D:Chart E 6 2)
    (rk:rank E=8) (hd:HasMinDistanceAtLeast E 26) (ev:∀ x:E,2∣wt x.val)
    (hf:full E) (hi:Function.Injective (column E)) (br:delta E=112)
    (rad:Module.finrank F (radical E)=2) (cap:∀ x:E,wt x.val≤42)
    (R:RemainingAfter36 D) (m:D.nConst=13) :
    D.markSum≠0 := by
  intro z
  have empty:nonsing E=∅:=by
    by_contra ne
    have h:=R.1.1.2.1 (Finset.nonempty_iff_ne_empty.mpr ne)
    omega
  exact EightOdd.no_thirteen_zero_40 D rk hd ev hf hi br rad empty m z (R.2 m z)
    (fun x=>(cap x).trans (by decide))

theorem remaining112_thirteen_nonzero (d26:D26) :
    (∃ C:BinaryCode 57,rank C=8 ∧ HasMinDistanceAtLeast C 26) ↔
    ∃ E:BinaryCode 57,rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧ (∀ x:E,2∣wt x.val) ∧
      full E ∧ Function.Injective (column E) ∧ delta E=112 ∧ Module.finrank F (radical E)=2 ∧
      (∃ D:Chart E 6 2,RemainingAfter36 D) ∧
      (∀ D:Chart E 6 2,RemainingAfter36 D ∧ (D.nConst=13→D.markSum≠0)) ∧
      (∀ x:E,wt x.val≤42) ∧ 11≤Binary60.lines E Finset.univ := by
  constructor
  · intro h
    obtain ⟨E,rk,hd,ev,hf,hi,br,rad,⟨D,R⟩,all,cap,b⟩:=(remaining112_after36 d26).mp h
    exact ⟨E,rk,hd,ev,hf,hi,br,rad,⟨D,R⟩,
      fun X=>⟨all X,thirteen_sum_nonzero X rk hd ev hf hi br rad cap (all X)⟩,cap,b⟩
  · rintro ⟨E,rk,hd,_⟩
    exact ⟨E,rk,hd⟩

end Binary57
