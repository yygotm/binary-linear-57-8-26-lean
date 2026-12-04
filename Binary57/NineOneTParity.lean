import Binary57.NineOneSpectrum
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary57.NineOneAggregate
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

theorem tParity_height (ev:∀ x:C,2∣wt x.val) (x:C):
    ((halfBit x.val).val:ℤ)=1-tval x.val%2 ∧ height x.val=tval x.val/2 := by
  have o:=odd_sign ev x
  change 2*(tval x.val%2)=1+sign (halfBit x.val) at o
  have t:=t_split (ev x)
  unfold bitOdd at t
  rcases Binary60.Low.bitCases (halfBit x.val) with r|r
  · rw [r,show sign (0:F)=1 by decide] at o
    rw [r,ZMod.val_zero,Nat.cast_zero]
    omega
  · rw [r,show sign (1:F)= -1 by decide] at o
    rw [r,ZMod.val_one,Nat.cast_one]
    omega

theorem four_height_count (ev:∀ x:C,2∣wt x.val) (top:∀ x:C,wt x.val≤42) :
    (heightCount 4 : C→ℤ)=indexCount 8 := by
  funext x
  have h:=tParity_height ev x
  have cap:=top x
  have t:=weight_t (ev x)
  change (wt x.val:ℤ)=26+2*tval x.val at t
  have key:height x.val=4 ↔ tval x.val=(8:ℕ):=by omega
  simp only [heightCount,indexCount,key]

end Binary57.Chart.OneProjection
