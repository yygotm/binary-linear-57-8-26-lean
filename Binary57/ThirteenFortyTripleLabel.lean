import Binary57.ThirteenFortyTripleCheck0
import Binary57.ThirteenFortyTripleCheck1
import Binary57.ThirteenFortyTripleCheck2
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks LocalPrices FortyChart PairNormal
open LocalPrices.EvenAux
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2450000

variable {C:BinaryCode 57} {D:Chart C 6 2} (H:FortyChart D)

theorem three_match (i:Fin 3):
    (∀ x:Word 6,x≠0→numericHeight 3 (threeSet i) (threeUpdate i x)=M4.data.height x) ∧
    (∀ x:Word 6,(chartBit 3 (threeUpdate i x)).val=M4.data.quad x) := by
  fin_cases i
  · exact three_match0
  · exact three_match1
  · exact three_match2

theorem no_row_three (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=13) (s:D.markSum=0) (w:mass (D.auxG 6)=40)
    (top:∀ x:C,wt x.val≤44) (kind:H.m=3) : False := by
  obtain ⟨i,O⟩:=positive_row_three H hk ev hf br hr m s w kind
  have side (j:Fin 8):j.val<3↔(threePerm i j).val<3 :=
    (by decide : ∀ (i:Fin 3) (j:Fin 8),j.val<3↔(threePerm i j).val<3) i j
  obtain ⟨R,hR⟩:=block_reorder (threePerm i) side
  have lin (x:Word 6):R x=threeUpdate i x:=by
    have e:=takeBlock_left (R x)
    rw [hR] at e
    exact e.symm
  apply no_model M4.data M4.verified (R.trans H.E) _ _ hk hd ev hf hi br hr empty m top
  · intro x nx
    change D.layerMass (H.E (R x))=_
    rw [H.numeric_height hk ev hf hi br hr m s,O,kind,lin]
    exact (three_match i).1 x nx
  · intro x
    change (D.qBase (H.E (R x))).val=_
    rw [H.q,kind,lin]
    exact (three_match i).2 x

end Binary57.EightOdd
