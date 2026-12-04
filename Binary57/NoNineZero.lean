import Binary57.NoNineZeroTwiceTriple
import Binary57.NineZeroFourGauge
import Binary57.NoNineZeroPairs

namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks

theorem no_nine_zero {C:BinaryCode 57} (D:Chart C 6 2)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=9) (zero:D.markSum=0) (top:∀ x:C,wt x.val≤44):False:=by
  obtain ⟨H⟩:=NineZero.nine_block_chart D m hk hd ev hf hi br hr zero
  have o : ∀ k:Fin 4,(k=0∨k=1)∨k=2∨k=3:=by decide
  rcases o H.kind with small|four|pairs
  · exact NineZero.no_twice_triple H small hk hd ev hf hi br hr empty top
  · exact NineZero.FourNormal.no_1224 H four hk hd ev hf hi br hr empty top
  · exact NineZero.no_2223 H pairs hk hd ev hf hi br hr empty top

end Binary57.Chart
