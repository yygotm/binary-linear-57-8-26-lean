import Binary57.NoFiveRankFour
import Binary57.PentagonClose
import Binary57.FivePositiveClosed
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1150000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem no_elliptic_five (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=5)
    (top:∀ x:C,wt x.val≤44) : False := by
  have empty:=D.five_positive_closed hk hd ev hf hi br hr m top
  by_cases onto:Function.Surjective (D.siteEval m)
  · obtain ⟨M,cap⟩:=D.pentagon_mass_model m hk hd ev hf hi br hr empty onto
    have h:=D.heights_plane hk ev (by omega) 0
    rw [m] at h
    have org:D.layerMass 0= -2:=by
      change 2*D.layerMass 0=_ at h
      rw [show D.qBase 0=0 by simp [qBase,halfBit],show D.aConst 0=0 by simp [aConst]] at h
      norm_num at h; omega
    have freq:=D.five_seven_frequency hk hd ev hf hi br hr empty (Or.inl m)
    exact PentagonModel.no_pentagon_model M hk hd ev hi (by omega) cap org (freq.1 m)
  · exact D.no_five_rank_four m hk hd ev hf hi br hr empty onto
end Binary57.Chart
