import Binary57.ThirteenFortyCheck01At0
import Binary57.ThirteenFortyCheck01At1
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks LocalPrices
open LocalPrices.EvenAux FortyChart
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000

variable {C:BinaryCode 57} {D:Chart C 6 2} (H:FortyChart D)

theorem no_first_charts (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=13) (s:D.markSum=0) (top:∀ x:C,wt x.val≤44)
    (choice:H.m=0 ∨ H.m=1) : False := by
  have O:=positive01 H.m choice H.positive H.positive_contains_twos H.positive_triangles
  have side (j:Fin 8):j.val<3↔(equ01 H.m j).val<3:=
    (by decide : ∀ (m:Fin 5) (j:Fin 8),j.val<3↔(perm01 m j).val<3) H.m j
  obtain ⟨R,hR⟩:=block_reorder (equ01 H.m) side
  have lin (x:Word 6):R x=update01 H.m x:=by
    have t:=takeBlock_left (R x)
    rw [hR] at t
    exact t.symm
  have law (x:Word 6):D.layerMass (H.E (R x))=numericHeight H.m (fixedPositive01 H.m) (update01 H.m x):=by
    rw [H.numeric_height hk ev hf hi br hr m s,O,lin]
  have q (x:Word 6):(D.qBase (H.E (R x))).val=(chartBit H.m (update01 H.m x)).val:=by
    rw [H.q,lin]
  rcases choice with z|z
  · apply no_model M0.data M0.verified (R.trans H.E) _ _ hk hd ev hf hi br hr empty m top
    · exact fun x nx=>(law x).trans (by simpa only [z] using check01_0.1 x nx)
    · exact fun x=>(q x).trans (by simpa only [z] using check01_0.2 x)
  · apply no_model M1.data M1.verified (R.trans H.E) _ _ hk hd ev hf hi br hr empty m top
    · exact fun x nx=>(law x).trans (by simpa only [z] using check01_1.1 x nx)
    · exact fun x=>(q x).trans (by simpa only [z] using check01_1.2 x)

end Binary57.EightOdd
