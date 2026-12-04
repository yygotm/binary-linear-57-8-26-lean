import Binary57.HyperScores
import Binary57.EllipticPlaneWeights
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
variable {C : BinaryCode 57}
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem odd_time_sum (ev : ∀ x:C,2∣wt x.val) :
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

private theorem same_parity_lower (u v:ℤ) (nu:0≤u) (nv:0≤v) (eq:u%2=v%2) :
    u*(u%2)+v*(v%2)-(u%2)*(v%2) ≤ u*v := by
  rcases (show u%2=0 ∨ u%2=1 by omega) with z|o
  · rw [←eq,z]; simpa using mul_nonneg nu nv
  · have a:1≤u:=by omega
    have b:1≤v:=by omega
    rw [←eq,o]; simp only [mul_one]
    nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

private theorem root_pair_nonneg (hd : HasMinDistanceAtLeast C 26) (c x:C) (j:Fin 57)
    (hj:c.val j≠0) (m:x∈(Binary58.half C j).erase (0:C)) :
    0 ≤ tval x.val ∧ 0 ≤ tval (x+c).val := Binary57.pair_nonneg hd c x j hj m

private theorem root_pair_lower (hd : HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (c:C) (rc:c∈radical C) (oc:bitOdd c.val=1) (j:Fin 57) (hj:c.val j≠0) (x:C)
    (m:x∈(Binary58.half C j).erase (0:C)) :
    tval x.val * bitOdd x.val + tval (x+c).val * bitOdd (x+c).val - bitOdd x.val*bitOdd (x+c).val ≤
      tval x.val*tval (x+c).val := by
  have uv:=root_pair_nonneg hd c x j hj m
  exact same_parity_lower _ _ uv.1 uv.2 (rad_matching ev c rc oc x)

 
theorem elliptic_root_inequality (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (br : delta C=112) {c:C} (rc : c∈radical C) (nc : c≠0) :
    240-19*tval c.val ≥ 56+2*singularTotal C-tval c.val := by
  obtain ⟨j,hj⟩:=active_bit (n:=57) (C:=C) (c:=c) nc
  have q := singular_radical_of_unbalanced hk ev (by rw [br]; decide : delta C≠128) rc
  have t := HyperScores.time_at ev c
  rw [HyperScores.time,q,ZMod.val_zero,Nat.cast_zero,sub_zero] at t
  have oc : bitOdd c.val=1 := by unfold bitOdd; omega
  let P : Finset C := (Binary58.half C j).erase (0:C)
  let K (x:C) := tval x.val*bitOdd x.val
  let O (x:C) := bitOdd x.val*bitOdd (x+c).val
  let T (x:C) := tval x.val*tval (x+c).val
  have lo := Finset.sum_le_sum (root_pair_lower hd ev c rc oc j hj)
  change (∑ x∈P,((K x+K (x+c))-O x)) ≤ ∑ x∈P,T x at lo
  rw [Finset.sum_sub_distrib] at lo
  have p := (pair_moments hk hf hi ev c j hj).1
  change (∑ x∈P,T x)=240-19*tval c.val at p
  have odds := rad_both ev c rc oc j hj
  change 2*(∑ x∈P,O x)=_ at odds
  have split := split_sum c j hj K
  have all := odd_time_sum ev
  change (∑ x:C,K x)=_ at all
  have cut := Finset.sum_erase_add (Binary58.half C j) (fun x => K x+K (x+c))
    (by simp [Binary58.half] : (0:C)∈_)
  change (∑ x∈P,(K x+K (x+c)))+(K 0+K (0+c))=_ at cut
  have at0 : K 0= -13 := by norm_num [K,bitOdd,tval_zero]
  simp only [at0,zero_add] at cut
  have atc : K c=tval c.val := by simp [K,oc]
  rw [atc] at cut
  rw [br] at odds all
  omega

variable (D : Chart C 6 2)
 
theorem five_seven_root_cap (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (br : delta C=112) (hr : Module.finrank F (radical C)=2) (empty : nonsing C=∅)
    (small : D.nConst=5 ∨ D.nConst=7) (u:Word 2) (nu:u≠0) :
    0 ≤ D.ht 0 u ∧ D.ht 0 u ≤ 2 := by
  have ne : D.word 0 u ≠ 0 := fun eq=>nu (congrArg Prod.snd (D.coords.map_eq_zero_iff.mp eq))
  have q := D.q_descends hk ev (by omega) 0 u
  have q0 : D.qBase 0=0 := by simp [qBase,halfBit]
  have a := elliptic_root_inequality hk hd ev hf hi br (D.root u) ne
  change 240-19*tval (D.word 0 u).val ≥ 56+2*singularTotal C-tval (D.word 0 u).val at a
  have b := (singular_plane hk ev hf hi D hr).1 br
  rw [empty,Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero] at b
  have t := HyperScores.time_at ev (D.word 0 u)
  rw [HyperScores.time,q,q0,ZMod.val_zero,Nat.cast_zero,sub_zero] at t
  change tval _ = 2*D.ht 0 u+1 at t
  exact ⟨height_nonneg_word hd ev _ ne,by rcases small with s|s <;> omega⟩
end Binary57.Chart
