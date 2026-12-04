import Binary57.NineAux28Model
import Binary57.FamilyNine04Profile
import Binary57.LargeCap42
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 940000

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem no_nine28_nonsingular_sum (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (m:D.nConst=9) (ns:D.markSum≠0)
    (s:D.qBase D.markSum=1) (w:mass (D.auxG 4)=28) (cap:∀ x:C,wt x.val≤42) : False := by
  obtain ⟨T,Q,even,law,_,dim⟩:=D.nine_aux_twenty_eight hk hd ev br hr hf hi empty m ns w
  obtain ⟨H⟩:=D.nine_aux28_coordinates hk ev br hi hr empty T Q law ns s dim
  obtain ⟨M,q⟩:=H.fit_canonical_model hk ev br hi hr empty Q law even hf m
  exact LocalPrices.FamilyNine04.no_model M hk hd ev hf hi br hr empty m cap q

end Binary57.Chart
