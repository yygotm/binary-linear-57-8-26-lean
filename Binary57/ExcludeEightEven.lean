import Binary57.NoEightEvenEleven
import Binary57.NoEightEvenFifteen
import Binary57.Aux24EllipticFrame

namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2480000

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem eight_origin (h:Fin 3):
    D.auxG (5+h.val) 0=if h=2 then 0 else 1:=by
  fin_cases h <;> norm_num [auxG,rho,aConst,qBase,halfBit] <;> decide

theorem eight_odd_blocks_only (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (top:∀ x:C,wt x.val≤42) (b11:11≤Binary60.lines C Finset.univ)
    (h:Fin 3) (m:D.nConst=2*(5+h.val)+1) (ns:D.markSum≠0) (aux:mass (D.auxG (5+h.val))=24)
    (h1:h≠1):
    ∃ (T:ExcessEvaluation D 8) (L:Submodule F (Word 6)) (Q:L→F) (a:Word 8),
      wt a=3 ∧ (∀ y:Word 8,y∈T.eval.range↔dot a y=0∧dot fullEight y=0) ∧
      Module.finrank F L=4 ∧ degreeLE 2 Q ∧ Q 0=0 ∧
      (∑ u:L,sign (Q u))=(if h=2 then 4 else -4) ∧
      D.qBase D.markSum=1 ∧ (∀ i,D.auxG (5+h.val) (T.point i)=0) ∧
      Function.Injective T.eval ∧ (∀ x,2∣wt (T.eval x)) ∧
      (∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
        2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks (5+h.val) p.val) ∧
      (∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks (5+h.val) p) ∧
      (∀ p,halfBit (T.eval p)=D.qBase p+(if p∈L then 0 else 1)):=by
  obtain ⟨T,L,Q,dim,deg,q0,g,s,off,even,lawL,lawO,par,ker⟩:=
    D.eight_aux_embedding hk hd ev br hr hf hi empty (5+h.val) (by omega) (by omega) m ns aux
  have hn:5+h.val≠6:=by
    intro e
    apply h1
    apply Fin.ext
    omega
  have gg:(∑ u:L,sign (Q u))=(if h=2 then 4 else -4):=by
    rw [g,D.eight_origin h]
    by_cases k:h=2 <;> simp only [k,ite_true,ite_false] <;> decide
  have inj:=D.aux24_evaluation_injective (5+h.val) hn T L ker
  obtain ⟨a,aw,checks⟩:=D.eight_blocks T hr inj even
  have no4:wt a≠4:=by
    intro four
    obtain ⟨B⟩:=EightEven.block44_coordinates T inj a four checks
    obtain ⟨G⟩:=EightEven.aux24_even_chart B hk ev hi br hr empty L dim (5+h.val) even par lawO
    have pick:h=0∨h=2:=(by decide : ∀ h:Fin 3,h≠1→h=0∨h=2) h h1
    rcases pick with rfl|rfl
    · exact EightEven.no_even_eleven G hk hd ev hf hi br hr empty top m Q q0 deg gg lawL lawO
    · exact EightEven.no_even_fifteen G hk hd ev hf hi br hr empty top b11 m Q q0 deg gg lawL lawO
  exact ⟨T,L,Q,a,aw.resolve_right no4,checks,dim,deg,q0,gg,s,off,inj,even,lawL,lawO,par⟩

end Binary57.Chart
