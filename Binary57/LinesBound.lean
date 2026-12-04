import Binary57.WeightBounds
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open Binary60 (lines)
open scoped BigOperators Classical
set_option maxRecDepth 4096

theorem six_height_table : ∀ i : Fin 7, let u : ℤ := i.val
    u*(6-u) - 5*(u%2) ≤ u*(u-1)*(6-u) := by decide

theorem eleven_lines {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (hf : full C) (hi : Function.Injective (column C)) (ev : ∀ x : C, 2 ∣ hammingNorm x.val) :
    11 ≤ lines C Finset.univ := by
  by_contra! h
  have small : lines C Finset.univ ≤ 10 := by omega
  let S := (Finset.univ : Finset C).erase 0
  let t := fun x : C => tval x.val
  let o := fun x : C => bitOdd x.val
  have bound (x : C) (hx : x ∈ S) :
      t x*(6-t x)-5*o x ≤ t x*(t x-1)*(6-t x) := by
    have top := small_lines_t hk hd hf hi ev small x
    have lo := hd x.val x.property (fun e => (Finset.mem_erase.mp hx).1 (Subtype.ext e))
    have nonneg : 0 ≤ t x := by dsimp [t,tval]; omega
    change t x ≤ 6 at top
    have h := six_height_table ⟨(t x).toNat,by omega⟩
    simp only [Int.toNat_of_nonneg nonneg] at h
    dsimp only [o,bitOdd,t] at h ⊢
    exact h
  have sum := Finset.sum_le_sum bound
  have expand1 (x : C) : t x*(6-t x)-5*o x=6*t x-(t x)^2-5*o x := by ring
  have expand2 (x : C) : t x*(t x-1)*(6-t x)=7*(t x)^2-6*t x-(t x)^3 := by ring
  simp_rw [expand1,expand2] at sum
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at sum
  obtain ⟨s1,s2,s3⟩ := shifted_nonzero hk hf hi ev
  have os := bitOdd_sum ev
  have cut := Finset.sum_erase_add o (s:=Finset.univ) (Finset.mem_univ (0:C))
  have zero : o 0=1 := by norm_num [o,bitOdd,tval_zero]
  change (∑ x ∈ S, o x)+o 0=∑ x : C,o x at cut
  change (∑ x : C,o x)=(delta C:ℤ) at os
  change (∑ x ∈ S,t x)=333 at s1
  change (∑ x ∈ S,(t x)^2)=1143 at s2
  change (∑ x ∈ S,(t x)^3)=6117-24*lines C Finset.univ at s3
  have D := (candidate_range (candidates hk hd ev)).2
  omega

end Binary57
