import Binary57.EllipticPairMeaning
import Binary57.EllipticPriceFirst
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem prices_complete (r:Fin 4):∀ a b:Kind57,coversPair r a b:=by
  fin_cases r
  · exact prices_first
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prices_negative : ∀ r:Fin 4,(∑ t:Kind57,pop r t*price r t)<0:=by decide +kernel

theorem elliptic_has_mark {C:BinaryCode 57} (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (top:∀ x:C,wt x.val≤44) : nonsing C≠∅ := by
  intro empty
  obtain ⟨r,ha,hm⟩:=actual_table hk hd ev hf hi ell hr empty top
  obtain ⟨c,kind⟩:=pivot_exists hk hd ev hf hi ell hr empty top
  have low:=charge_lower hk hd ev hf hi ell hr empty top c kind r ha hm (prices_complete r)
  rw [charge_total hk hd ev hf hi ell hr empty top c kind r ha hm] at low
  have neg:=prices_negative r; omega
end Binary57.Marks
