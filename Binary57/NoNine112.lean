import Binary57.NoNineZero
import Binary57.NoNine28
import Binary57.NoNineAux24RankFive
import Binary57.NoNineAux24RankSix

namespace Binary57
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2450000

theorem Chart.no_nine24 {C:BinaryCode 57} (D:Chart C 6 2)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (m:D.nConst=9) (ns:D.markSum≠0)
    (w:mass (D.auxG 4)=24) (cap:∀ x:C,wt x.val≤42):False:=by
  obtain ⟨T,L,Q,dim,deg,q0,g,s,off,even,lawL,lawO,par,iso,ker⟩:=
    D.nine_aux_twenty_four hk hd ev br hr hf hi empty m ns w
  have r:=T.eval.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at r
  by_cases k:Module.finrank F T.eval.ker=1
  · obtain ⟨S⟩:=NineAux24.site_chart T hr (by omega) even
    obtain ⟨H⟩:=NineAux24.rank_five_chart S hk ev hi br hr empty L dim Q deg q0 g ns even par iso k lawL lawO
    exact NineAux24.no_rank_five_model H hk hd ev hf hi br hr empty m cap lawL lawO
  · obtain ⟨F⟩:=NineAux24.full_seven T (by omega) even
    obtain ⟨H⟩:=NineAux24.normalized_checks F hk ev br hr L dim par
    have inc:=D.positive_incidence hk ev hf br hr 4 (by simpa using m) ns w T L Q dim q0 g off lawL lawO
    exact NineAux24.no_rank_six_model H hk hd ev hf hi br hr empty m cap ns s Q deg q0 dim g inc par lawL lawO

theorem Chart.no_nine_of_remaining {C:BinaryCode 57} (D:Chart C 6 2)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (R:RemainingAfter36 D) (cap:∀ x:C,wt x.val≤42) :
    D.nConst≠9:=by
  intro m
  by_cases s:D.markSum=0
  · exact D.no_nine_zero hk hd ev hf hi br hr empty m s (fun x=>(cap x).trans (by decide))
  · have a:mass (D.auxG 4)=24∨mass (D.auxG 4)=28:=
      R.1.2.1.2.2.2.1 4 (by decide) (by decide) m empty s
    exact a.elim (fun a=>D.no_nine24 hk hd ev hf hi br hr empty m s a cap)
      (fun a=>D.no_nine28 hk hd ev hf hi br hr empty m s a cap)

end Binary57
