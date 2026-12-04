import Binary57.HyperScores
import Binary57.EllipticPlaneWeights
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
variable {C : BinaryCode 57}
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

 
theorem sum_odd_time (ev : ∀ x:C,2∣wt x.val) :
    (∑ x:C, tval x.val*bitOdd x.val) = 2*singularTotal C+(delta C:ℤ)-14 := by
  let h (x:C) : ℤ := if halfBit x.val=0 then height x.val else 0
  have erase := Finset.sum_erase_add (Finset.univ:Finset C) h (Finset.mem_univ 0)
  have origin : h 0 = -7 := by norm_num [h,height,halfBit]
  change singularTotal C+h 0=∑ x:C,h x at erase
  have row (x:C) : tval x.val * bitOdd x.val = 2*h x + bitOdd x.val := by
    have t := HyperScores.time_at ev x
    rcases Binary60.Low.bitCases (halfBit x.val) with q|q <;> rw [HyperScores.time,q] at t
    · have odd : bitOdd x.val=1 := by unfold bitOdd; simp only [ZMod.val_zero,Nat.cast_zero,sub_zero] at t; omega
      simp only [h,q,ite_true,odd,mul_one]; simpa only [ZMod.val_zero,Nat.cast_zero,sub_zero] using t
    · have even : bitOdd x.val=0 := by unfold bitOdd; simp only [ZMod.val_one,Nat.cast_one] at t; omega
      simp [h,q,even]
  simp_rw [row]; rw [Finset.sum_add_distrib,←Finset.mul_sum,bitOdd_sum ev]; omega

end Binary57.Chart
