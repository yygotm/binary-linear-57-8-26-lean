import Binary57.NoSixRankFour
import Binary57.NoSixOddEleven
import Binary57.NoSixOddThirteen
import Binary57.NoSixOddFifteen
import Binary57.NoSixSingEleven
import Binary57.NoSixSingThirteen
import Binary57.NoSixSingFifteen

namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic

theorem no_large_six {C:BinaryCode 57} (D:Chart C 6 2)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤42) (b11:11≤Binary60.lines C Finset.univ)
    (h:ℕ) (lo:5≤h) (up:h≤7) (m:D.nConst=2*h+1) (ns:D.markSum≠0) (aux:mass (D.auxG h)=28):False:=by
  obtain ⟨T,Q,dim,par,e⟩:=D.six_rank_five_survivor hk hd ev hf hi br hr empty top b11 h lo up m ns aux
  rcases (show h=5∨h=6∨h=7 by omega) with rfl|rfl|rfl
  · rcases Binary60.Low.bitCases (D.qBase D.markSum) with s|s
    · exact SixSingRankFive.no_singular_eleven D T hk hd ev hf hi br hr empty top m s ns Q par dim e
    · exact OddSixCoordinates.no_odd_eleven D T hk hd ev hf hi br hr empty top m s ns Q par dim e
  · rcases Binary60.Low.bitCases (D.qBase D.markSum) with s|s
    · exact SixSingRankFive.no_singular_thirteen D T hk hd ev hf hi br hr empty top b11 m s ns Q par dim e
    · exact OddSixCoordinates.no_odd_thirteen D T hk hd ev hf hi br hr empty top b11 m s ns Q par dim e
  · rcases Binary60.Low.bitCases (D.qBase D.markSum) with s|s
    · exact SixSingRankFive.no_singular_fifteen D T hk hd ev hf hi br hr empty top b11 m s ns Q par dim e
    · exact OddSixCoordinates.no_odd_fifteen D T hk hd ev hf hi br hr empty top b11 m s ns Q par dim e

end Binary57.Chart
