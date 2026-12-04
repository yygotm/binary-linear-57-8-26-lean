import Binary57.NoEightOddEleven
import Binary57.RemainingLarge24

namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192

theorem no_eleven24 {C:BinaryCode 57} (D:Chart C 6 2)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (top:∀ x:C,wt x.val≤42) (b11:11≤Binary60.lines C Finset.univ)
    (m:D.nConst=11) (ns:D.markSum≠0) (aux:mass (D.auxG 5)=24):False:=by
  obtain ⟨T,L,Q,a,aw,range,dim,deg,qz,g,s,off,inj,_,lawL,lawO,par⟩:=
    D.eight_odd_blocks_only hk hd ev hf hi br hr empty top b11 0 m ns aux (by decide)
  have gauss:(∑ u:L,sign (Q u))= -4:=g
  obtain ⟨H⟩:=EightOdd.choose_odd_model hk ev br hr dim inj par a aw range
  have inc:=D.aux24_elliptic_incidence hk ev hf br hr 5 m ns aux T L Q dim qz gauss off lawL lawO
  exact EightOdd.no_odd_eleven H hk hd ev hf hi br hr empty top m ns s inj Q dim deg qz gauss inc par lawL lawO

end Binary57.Chart

namespace Binary57
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical

theorem remaining_thirteen_fifteen (d26:D26) :
    (∃ C:BinaryCode 57,rank C=8 ∧ HasMinDistanceAtLeast C 26) ↔
    ∃ E:BinaryCode 57,rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧ (∀ x:E,2∣wt x.val) ∧
      full E ∧ Function.Injective (column E) ∧ delta E=112 ∧ Module.finrank F (radical E)=2 ∧
      nonsing E=∅ ∧ Nonempty (Chart E 6 2) ∧
      (∀ D:Chart E 6 2, RemainingAfter36 D ∧ D.markSum≠0 ∧
        ((D.nConst=13 ∧ mass (D.auxG 6)=24) ∨ (D.nConst=15 ∧ mass (D.auxG 7)=24))) ∧
      (∀ x:E,wt x.val≤42) ∧ 11≤Binary60.lines E Finset.univ :=by
  constructor
  · intro t
    obtain ⟨E,k,d,ev,hf,hi,br,hr,empty,chart,all,cap,b11⟩:=(remaining_large24 d26).mp t
    refine ⟨E,k,d,ev,hf,hi,br,hr,empty,chart,fun D=>?_,cap,b11⟩
    obtain ⟨r,ns,h,lo,up,m,aux⟩:=all D
    refine ⟨r,ns,?_⟩
    rcases (show h=5∨h=6∨h=7 by omega) with rfl|rfl|rfl
    · exact (D.no_eleven24 k d ev hf hi br hr empty cap b11 m ns aux).elim
    · exact Or.inl ⟨m,aux⟩
    · exact Or.inr ⟨m,aux⟩
  · rintro ⟨E,k,d,_⟩
    exact ⟨E,k,d⟩

end Binary57
