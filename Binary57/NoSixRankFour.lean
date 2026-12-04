import Binary57.NoSixRankFourSmall
import Binary57.SixRankFourNonsingModel
import Binary57.FamilyFifteen07Close
import Binary57.FamilyFifteen08Close
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2450000

variable {C:BinaryCode 57} (D:Chart C 6 2)

 
theorem no_six_rank_four (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (top:∀ x:C,wt x.val≤42) (b11:11≤Binary60.lines C Finset.univ)
    (h:ℕ) (hh:h=5 ∨ h=6 ∨ h=7) (m:D.nConst=2*h+1) (ns:D.markSum≠0)
    (T:ExcessEvaluation D 6) (Q:Word 6→F)
    (par:∀ x,2∣wt (T.eval x)) (dim:Module.finrank F T.eval.range=4)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x):False :=by
  rcases Binary60.Low.bitCases (D.qBase D.markSum) with s|s
  · by_cases r:h=7
    · rcases D.six_rank_four_singular_models hk hd ev hf hi br hr empty h hh m ns s T Q par dim law with a|a|a
      · omega
      · omega
      · rcases a.2 with ⟨M,q⟩|⟨M,q⟩
        · exact FamilyFifteen07.no_model M hk hd ev hf hi br hr empty (by omega) top b11 q
        · exact FamilyFifteen08.no_model M hk hd ev hf hi br hr empty (by omega) top b11 q
    · exact D.no_six_rank_four_singular_small hk hd ev hf hi br hr empty top b11 h (by omega) m ns s T Q par dim law
  · rcases hh with r|r|r
    · subst h
      exact D.six_aux_rank_four_nonsingular hk ev br hi hr empty T Q 5 (by decide) s par dim law
    · subst h
      exact SixRankFourNonsing.no_six_rank_four_nonsing D hk hd ev hf hi br hr empty top b11 m ns s T Q par dim law
    · subst h
      exact D.six_aux_rank_four_nonsingular hk ev br hi hr empty T Q 7 (by decide) s par dim law

theorem six_rank_five_survivor (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (top:∀ x:C,wt x.val≤42) (b11:11≤Binary60.lines C Finset.univ)
    (h:ℕ) (lo:5≤h) (up:h≤7) (m:D.nConst=2*h+1) (ns:D.markSum≠0) (aux:mass (D.auxG h)=28):
    ∃ (T:ExcessEvaluation D 6) (Q:Word 6→F),Module.finrank F T.eval.range=5 ∧
      (∀ x,2∣wt (T.eval x)) ∧
      ∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x :=by
  obtain ⟨T,Q,par,law,dim⟩:=D.six_aux_embedding hk hd ev br hr hf hi empty h lo up m ns aux
  have four:Module.finrank F T.eval.range≠4:=fun e=>
    D.no_six_rank_four hk hd ev hf hi br hr empty top b11 h (by omega) m ns T Q par e law
  exact ⟨T,Q,by omega,par,law⟩

end Binary57.Chart
