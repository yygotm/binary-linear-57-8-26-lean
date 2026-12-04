import Binary57.SixRankFourSingularModels
import Binary57.FamilyEleven02Close
import Binary57.FamilyThirteen04Close
import Binary57.FamilyThirteen05Close
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem no_six_rank_four_singular_small (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (top:∀ x:C,wt x.val≤42) (b11:11≤Binary60.lines C Finset.univ)
    (h:ℕ) (hh:h=5 ∨ h=6) (m:D.nConst=2*h+1) (ns:D.markSum≠0)
    (s:D.qBase D.markSum=0) (T:ExcessEvaluation D 6) (Q:Word 6→F)
    (par:∀ x,2∣wt (T.eval x)) (dim:Module.finrank F T.eval.range=4)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x):False :=by
  rcases D.six_rank_four_singular_models hk hd ev hf hi br hr empty h (by omega) m ns s T Q par dim law with a|a|a
  · obtain ⟨h5,⟨M,q⟩⟩:=a
    exact FamilyEleven02.no_model M hk hd ev hf hi br hr empty (by omega) top q
  · obtain ⟨h6,R⟩:=a
    rcases R with ⟨M,q⟩|⟨M,q⟩
    · exact FamilyThirteen04.no_model M hk hd ev hf hi br hr empty (by omega) top b11 q
    · exact FamilyThirteen05.no_model M hk hd ev hf hi br hr empty (by omega) top b11 q
  · omega

end Binary57.Chart
