import Binary57.ThirteenFortyPairCheck00
import Binary57.ThirteenFortyPairCheck01
import Binary57.ThirteenFortyPairCheck02
import Binary57.ThirteenFortyPairCheck03
import Binary57.ThirteenFortyPairCheck10
import Binary57.ThirteenFortyPairCheck11
import Binary57.ThirteenFortyPairCheck12
import Binary57.ThirteenFortyPairCheck13
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks LocalPrices FortyChart PairNormal
open LocalPrices.EvenAux
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 3700000

theorem pairedChecked (i:Fin 2) (j:Fin 4):pairedCheck i j := by
  fin_cases i <;> fin_cases j
  · exact pairedChecked00
  · exact pairedChecked01
  · exact pairedChecked02
  · exact pairedChecked03
  · exact pairedChecked10
  · exact pairedChecked11
  · exact pairedChecked12
  · exact pairedChecked13

variable {C:BinaryCode 57} {D:Chart C 6 2} (H:FortyChart D)

theorem no_row_two (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=13) (s:D.markSum=0) (w:mass (D.auxG 6)=40)
    (top:∀ x:C,wt x.val≤44) (kind:H.m=2) : False := by
  obtain ⟨i,x,opts,e⟩:=positive_row_two H hk ev hf br hr m s w kind
  obtain ⟨j,hj⟩:∃ j:Fin 4,x=fourPick j:=by
    rcases opts with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  rw [hj] at e
  have side (p:Fin 8):p.val<3↔(pairedEquiv j p).val<3 :=
    (by decide : ∀ (j:Fin 4) (p:Fin 8),p.val<3↔(pairedPerm j p).val<3) j p
  obtain ⟨R,hR⟩:=block_reorder (pairedEquiv j) side
  have lin (x:Word 6):R x=pairedUpdate j x:=by
    have k:=takeBlock_left (R x)
    rw [hR] at k
    exact k.symm
  apply no_model (pairedData i) (pairedVerified i) (R.trans H.E) _ _ hk hd ev hf hi br hr empty m top
  · intro x nx
    change D.layerMass (H.E (R x))=_
    rw [H.numeric_height hk ev hf hi br hr m s,e,kind,lin]
    exact (pairedChecked i j).1 x nx
  · intro x
    change (D.qBase (H.E (R x))).val=_
    rw [H.q,kind,lin]
    exact (pairedChecked i j).2 x

theorem no_thirteen_zero_40 (D:Chart C 6 2) (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=13) (s:D.markSum=0) (w:mass (D.auxG 6)=40)
    (top:∀ x:C,wt x.val≤44):False := by
  obtain ⟨H⟩:=forty_coordinates D hk hd ev hf hi br hr empty m s w
  have n4: H.m≠4:=(H.positive_admissible hk ev hf br hr m s w).1
  have h:H.m=0 ∨ H.m=1 ∨ H.m=2 ∨ H.m=3:=
    (by decide : ∀ j:Fin 5,j≠4→j=0 ∨ j=1 ∨ j=2 ∨ j=3) H.m n4
  rcases h with h|h|h|h
  · exact no_first_charts H hk hd ev hf hi br hr empty m s top (Or.inl h)
  · exact no_first_charts H hk hd ev hf hi br hr empty m s top (Or.inr h)
  · exact no_row_two H hk hd ev hf hi br hr empty m s w top h
  · exact no_row_three H hk hd ev hf hi br hr empty m s w top h

end Binary57.EightOdd
