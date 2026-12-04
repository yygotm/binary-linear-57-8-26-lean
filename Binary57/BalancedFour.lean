import Binary57.RadicalPeriod
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

 

theorem linear_bit_budget {G : Type*} [AddCommGroup G] [Fintype G] (l : G →+ F) :
    2*(∑ x : G,((l x).val:ℤ)) ≤ Fintype.card G := by
  have h := char_sum l
  have t (x : G) : sign (l x)=1-2*((l x).val:ℤ) := (by decide : ∀ b : F,sign b=1-2*(b.val:ℤ)) _
  simp_rw [t] at h
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  split_ifs at h <;> omega

theorem balanced_not_radical_four {C : BinaryCode 57} (hk : rank C=8)
    (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C,2 ∣ wt x.val)
    (top : ∀ x : C,wt x.val≤48) (balanced : delta C=128) :
    Module.finrank F (radical C) ≠ 4 := by
  intro dim
  let R := (radical C).map C.subtype
  let e := Submodule.equivMapOfInjective C.subtype C.subtype_injective (radical C)
  have er : rank R=4 := e.finrank_eq.symm.trans dim
  have hc : Fintype.card R=16 := by
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F R=4 from er]; decide
  let root := fun y : R => (e.symm y).val
  have co (y : R) : (root y).val=y.val := congrArg Subtype.val (e.apply_symm_apply y)
  have mem (y : R) : root y ∈ radical C := (e.symm y).property
  let l : R →+ F :=
    { toFun := fun y => halfBit y.val
      map_zero' := by simp [halfBit]
      map_add' := fun y z => by
        have h := halfBit_add ev (root y) (root z)
        rw [mem z (root y),add_zero] at h
        simpa only [Submodule.coe_add,co] using h }
  have upper := linear_bit_budget l
  rw [hc] at upper
  have low (y : R) : (if y=0 then 0 else 32 : ℤ) ≤ (wt y.val:ℤ)+2*(l y).val := by
    by_cases hy : y=0
    · simp [hy]
    rw [if_neg hy]
    have hn : (root y).val≠0 := fun h => hy (Subtype.ext ((co y).symm.trans h))
    have d := hd _ (root y).property hn
    have p := radical_period hk hd ev top balanced (mem y) 0
    change heightParity (0+root y).val = heightParity (0:C).val at p
    rw [zero_add,co] at p
    have H0 : heightParity (0:C).val=1 := by
      unfold heightParity
      rw [show height (0:C).val = -7 by norm_num [height,halfBit]]
      decide
    rw [H0] at p
    have hp := (ZMod.intCast_eq_intCast_iff' (height y.val) 1 2).mp p
    norm_num1 at hp
    have fw := four_height (ev (root y))
    have qe := ev (root y)
    have rwts := nonsingular_root_weights hk hd ev (mem y) (c:=root y)
    rw [co] at d fw qe rwts
    change _≤(wt y.val:ℤ)+2*(halfBit y.val).val
    rcases (by decide : ∀ v : F,v=0 ∨ v=1) (halfBit y.val) with b|b
    · rw [b,ZMod.val_zero] at fw ⊢
      change 26 ≤ wt y.val at d
      change 4*height y.val=(wt y.val:ℤ)-28+2*(0:ℕ) at fw
      omega
    · have z := congrArg ZMod.val b
      simp only [halfBit,ZMod.val_natCast,ZMod.val_one] at z
      change 2 ∣ hammingNorm y.val at qe
      have rem : hammingNorm y.val%4=2 := by omega
      have maxw := top (root y)
      rw [co] at maxw
      obtain w|w := rwts rem maxw <;> rw [b,ZMod.val_one] <;>
        change wt y.val=_ at w <;> omega
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => low y)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at total
  have constant : (∑ y : R, (if y=0 then (0:ℤ) else 32))=15*32 := by
    have hset : (Finset.univ.filter fun y : R => ¬y=0)=Finset.univ.erase 0 := by ext; simp
    simp [Finset.sum_ite,hset,Finset.card_erase_of_mem,hc]
  rw [constant] at total
  have first := first_effective R
  rw [er] at first
  have le := effective_le R
  norm_num1 at total first
  omega

end Binary57
