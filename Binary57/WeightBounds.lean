import Binary57.PairParity
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open Binary60 (lines lines_nonneg)
open scoped BigOperators Classical
set_option maxRecDepth 4096

theorem candidate_range {k r : ℕ} (h : Candidate k r) : 96 ≤ k ∧ k ≤ 144 := by
  unfold Candidate at h
  omega

 
theorem point_table : ∀ i j : Fin 13,
    let u : ℤ := i.val
    let v : ℤ := j.val
    let odd := (u%2)*(v%2)
    odd ≤ u*v ∧ u*v-odd ≤ u*v*(u+v-2) ∧
    (u%2=v%2 → 2*(u*v-odd) ≤ u*v*(u+v-2)) := by decide

theorem weight_le_fortyeight {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (hf : full C) (hi : Function.Injective (column C)) (ev : ∀ x : C, 2 ∣ hammingNorm x.val)
    (c : C) : hammingNorm c.val ≤ 48 := by
  have maxw := weight_le_fifty hk hd hf hi ev
  by_contra! bad
  have hw : hammingNorm c.val=50 := by have := ev c; have := maxw c; omega
  have hn : c≠0 := by rintro rfl; simp at hw
  obtain ⟨j,hj⟩ := active_bit hn
  have hp := (pair_moments hk hf hi ev c j hj).1
  have hsum := nonrad_both hk ev c (weight_fifty_not_radical hk hd ev hw) j hj
  have ht : tval c.val=12 := by norm_num [tval,hw]
  have ho : bitOdd c.val=0 := by norm_num [bitOdd,ht]
  dsimp only at hp
  rw [ht] at hp
  rw [ho] at hsum
  have hh := Finset.sum_le_sum (s:=(Binary58.half C j).erase 0) (fun x hx => by
    obtain ⟨ha,hb⟩ := pair_nonneg hd c x j hj hx
    have oa : 0 ≤ bitOdd x.val := Int.emod_nonneg _ (by decide)
    have ob : 0 ≤ bitOdd (x+c).val := Int.emod_nonneg _ (by decide)
    exact mul_le_mul (show bitOdd x.val ≤ tval x.val by unfold bitOdd; omega)
      (show bitOdd (x+c).val ≤ tval (x+c).val by unfold bitOdd; omega) ob ha)
  have d := (candidate_range (candidates hk hd ev)).1
  omega

theorem pair_lower {C : BinaryCode 57} (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C, 2 ∣ hammingNorm x.val) (maxw : ∀ x : C,hammingNorm x.val≤50)
    (c : C) (j : Fin 57) (hj : c.val j ≠ 0) :
    let A := (Binary58.half C j).erase 0
    let t := fun x : C => tval x.val
    let o := fun x : C => bitOdd x.val
    let P := ∑ x ∈ A,t x*t (x+c)
    let O := ∑ x ∈ A,o x*o (x+c)
    let L := ∑ x ∈ A,t x*t (x+c)*(t x+t (x+c)-2)
    P-O ≤ L ∧ ((∀ x : C,o x=o (x+c)) → 2*(P-O) ≤ L) := by
  let A := (Binary58.half C j).erase 0
  let t := fun x : C => tval x.val
  let o := fun x : C => bitOdd x.val
  have top (x : C) : t x ≤ 12 := by
    have := weight_t (ev x); have := maxw x; dsimp [t]; omega
  have row (x : C) (hx : x ∈ (Binary58.half C j).erase 0) :
      t x*t (x+c)-o x*o (x+c) ≤ t x*t (x+c)*(t x+t (x+c)-2) ∧
      (o x=o (x+c) → 2*(t x*t (x+c)-o x*o (x+c)) ≤ t x*t (x+c)*(t x+t (x+c)-2)) := by
    obtain ⟨ha,hb⟩ := pair_nonneg hd c x j hj hx
    change 0 ≤ t x at ha
    change 0 ≤ t (x+c) at hb
    have h1 := top x
    have h2 := top (x+c)
    have z := (point_table ⟨(t x).toNat,by omega⟩ ⟨(t (x+c)).toNat,by omega⟩).2
    simp only [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb] at z
    dsimp only [o,bitOdd,t] at z ⊢
    exact z
  dsimp only
  constructor
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun x hx => (row x hx).1)
  · intro h
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum (fun x hx => (row x hx).2 (h x))

theorem small_lines_t {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (hf : full C) (hi : Function.Injective (column C)) (ev : ∀ x : C, 2 ∣ hammingNorm x.val)
    (small : lines C Finset.univ ≤ 10) (c : C) : tval c.val ≤ 6 := by
  by_contra! h
  have hn : c ≠ 0 := by rintro rfl; norm_num [tval_zero] at h
  obtain ⟨j,hj⟩ := active_bit hn
  have maxw := weight_le_fortyeight hk hd hf hi ev c
  have hw := weight_t (ev c)
  have hh : tval c.val≤11 := by omega
  obtain ⟨localEq,pos⟩ := local_inequality hk hd hf hi ev c j hj
  dsimp only at localEq pos
  have lpos := lines_nonneg C (outside c.val)
  have qpos := pos
  rw [localEq] at qpos
  have ht : tval c.val=7 := by
    have cases : tval c.val=7 ∨ tval c.val=8 ∨ tval c.val=9 ∨ tval c.val=10 ∨ tval c.val=11 := by omega
    rcases cases with h7|he|he|he|he
    · exact h7
    all_goals rw [he] at qpos; norm_num1 at qpos; omega
  have ho : bitOdd c.val=1 := by norm_num [bitOdd,ht]
  have P := (pair_moments hk hf hi ev c j hj).1
  dsimp only at P
  have D := (candidate_range (candidates hk hd ev)).2
  obtain ⟨h1,h2⟩ := pair_lower hd ev (weight_le_fifty hk hd hf hi ev) c j hj
  dsimp only at h1 h2
  rw [ht] at P localEq
  by_cases hr : c ∈ radical C
  · have hb := rad_both ev c hr ho j hj
    have le := h2 (rad_matching ev c hr ho)
    omega
  · have hb := nonrad_both hk ev c hr j hj
    rw [ho] at hb
    omega

end Binary57
