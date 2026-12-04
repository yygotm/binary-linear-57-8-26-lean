import Binary57.NoThirteenFive
import Binary57.NoEightOddThirteen
import Binary57.NoFifteen112

namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2550000

theorem no_thirteen24 {C:BinaryCode 57} (D:Chart C 6 2)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (top:∀ x:C,wt x.val≤42) (b11:11≤Binary60.lines C Finset.univ)
    (m:D.nConst=13) (ns:D.markSum≠0) (aux:mass (D.auxG 6)=24):False:=by
  obtain ⟨T,L,Q,dim,deg,qz,g,s,off,even,lawL,lawO,par,ker⟩:=
    D.eight_aux_embedding hk hd ev br hr hf hi empty 6 (by decide) (by decide) m ns aux
  have origin:D.auxG 6 0=1:=D.eight_origin 1
  have gauss:(∑ u:L,sign (Q u))= -4:=by rw [g,origin]; decide
  by_cases inj:Function.Injective T.eval
  · obtain ⟨a,aw,range⟩:=D.aux24_thirteen_odd hk ev hi br hr empty T L inj even par lawO
    obtain ⟨H⟩:=EightOdd.choose_odd_model hk ev br hr dim inj par a aw range
    have inc:=D.aux24_elliptic_incidence hk ev hf br hr 6 m ns aux T L Q dim qz gauss off lawL lawO
    exact EightOdd.no_odd_thirteen H hk hd ev hf hi br hr empty top b11 m ns s inj Q dim deg qz gauss inc par lawL lawO
  · have non:T.eval.ker≠⊥:=fun e=>inj (LinearMap.ker_eq_bot.mp e)
    obtain ⟨x,xk,xnz⟩:=(Submodule.ne_bot_iff T.eval.ker).mp non
    have xs:x=D.markSum:=((ker x (LinearMap.mem_ker.mp xk)).resolve_left xnz).1
    have ks:T.eval D.markSum=0:=xs ▸ LinearMap.mem_ker.mp xk
    have span:T.eval.ker=Submodule.span F {D.markSum}:=by
      ext y
      constructor
      · intro h
        rcases ker y (LinearMap.mem_ker.mp h) with z|z
        · exact z ▸ Submodule.zero_mem _
        · exact z.1 ▸ Submodule.mem_span_singleton_self _
      · intro hy
        exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr ks))) hy
    have d:=T.eval.finrank_range_add_finrank_ker
    rw [span,finrank_span_singleton ns,Module.finrank_fin_fun] at d
    exact ThirteenFive.no_five_thirteen T L Q hk hd ev hf hi br hr empty top b11 m ns aux
      dim deg qz gauss off (by omega) even ks ker par lawL lawO

end Binary57.Chart

namespace Binary57
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical

 

theorem noCode57_of_D26 : Binary58.NoCode 55 7 26 → Binary58.NoCode 57 8 26 :=by
  intro d26 hbad
  obtain ⟨E,k,d,ev,hf,hi,br,hr,empty,⟨D⟩,all,cap,b11⟩:=(remaining_thirteen d26).mp hbad
  obtain ⟨ns,m,aux⟩:=all D
  exact D.no_thirteen24 k d ev hf hi br hr empty cap b11 m ns aux

end Binary57
