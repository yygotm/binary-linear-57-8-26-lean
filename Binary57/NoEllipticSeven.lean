import Binary57.Seven4Close
import Binary57.Seven5Close
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical
set_option maxRecDepth 8192
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem no_elliptic_seven (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=7)
    (empty:nonsing C=∅) : False := by
  obtain ⟨w,ell,ran⟩:=D.seven_check_shortlist hk hd ev hf hi br hr m empty
  rcases ell with e|e
  · exact LocalPrices.Seven4.no_seven_check4 D hk hd ev hf hi br hr m empty w e ran
  · exact LocalPrices.Seven5.no_seven_check5 D hk hd ev hf hi br hr m empty w e ran
end Binary57.Chart
