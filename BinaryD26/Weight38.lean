import BinaryD26.Residual38
import BinaryD26.Weight44

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

private def cubic38 (r : ℕ) : ℤ :=
  if r=0 then 25262 else if r=7 then -154 else if r=8 then -50 else if r=11 then 150
  else if r=12 then -434 else if r=15 then -1898 else if r=16 then -1810 else 0

theorem exclude38 {C : BinaryCode 55} (hk : rank C = 7)
    (hd : HasMinDistanceAtLeast C 26) (even : ∀ x : C, 2 ∣ wt x.val)
    (c : C) : wt c.val ≠ 38 := by
  intro hw
  have hn : c ≠ 0 := by rintro rfl; simp [wt] at hw
  have len : wt c.val + 17 = 55 := by omega
  let p := cut c len
  let R := p.range
  let _ : Fintype R := Subtype.fintype (fun y => y ∈ R)
  have hr : rank R = 6 := cut_rank hk hd c hn (by omega) len
  have hm : HasMinDistanceAtLeast R 7 := by
    have h := cut_dist hd c len
    rw [hw] at h
    exact h
  let s : Finset ℕ := {0,26,28,30,32,36,38,40}
  have support (x : C) : wt x.val ∈ s := by
    by_cases hxc : x = c
    · simp [hxc, hw, s]
    have hwt := weight_mem55 hk hd even x
    have hb := other_weight hd hxc
    have h44 := exclude44 hk hd even x
    simp only [weights55, s, Finset.mem_insert, Finset.mem_singleton] at hwt ⊢
    omega
  let price (x : C) : ℤ := cost (wt x.val) + cost (wt (x+c).val)
  let lim (x : C) : ℤ := limit38 (wt (p x))
  let defect (x : C) : ℤ := lim x - price x
  let cubic (x : C) : ℤ := kraw 55 (wt x.val) 3
  have table : ∀ a b : s, 38 ≤ a.val+b.val → (a.val+b.val-38)/2 ∈ weights17 →
      let r := (a.val+b.val-38)/2
      let t := cost a.val + cost b.val
      t ≤ limit38 r ∧
        (limit38 r - t ≤ 1 → kraw 55 a.val 3 + kraw 55 b.val 3 = cubic38 r + 80*(limit38 r-t)) := by
    decide
  have pair (x : C) : price x ≤ lim x ∧
      (defect x ≤ 1 → cubic x + cubic (x+c) = cubic38 (wt (p x)) + 80 * defect x) := by
    have hpair := cut_pair c len x
    change wt x.val + wt (x+c).val = wt c.val + 2 * wt (p x) at hpair
    have r : (wt x.val + wt (x+c).val - 38)/2 = wt (p x) := by omega
    have hlo : 38 ≤ wt x.val + wt (x+c).val := by omega
    have hmem := weights_17_6_7 hr hm (⟨p x,x,rfl⟩ : R)
    change wt (p x) ∈ weights17 at hmem
    have h := table ⟨_, support x⟩ ⟨_, support (x+c)⟩
    dsimp only at h
    rw [r] at h
    exact h hlo hmem
  have upper := cut_pair_budget hd c hn (by omega) len
    (fun x => cost (wt x)) (fun y => limit38 (wt y)) (fun x => (pair x).1)
  have hInst : p.fintypeRange = Subtype.fintype (fun y => y ∈ R) := Subsingleton.elim _ _
  rw [hInst] at upper
  change (∑ x : C, cost (wt x.val)) ≤ ∑ y : R, limit38 (wt y.val) at upper
  have hb := (budgets hk hd even).2
  rw [hb] at upper
  have bc0 := bPairs_nonneg C
  rcases budget_17_6_7 hr hm with low | ⟨br, a7, a8, a11, a12, a15, a16, total⟩
  · omega
  have bc : bPairs C = 1 := by
    have hp := bPairs_pos_of_cut c len (show 0 < bPairs R by omega)
    change 0 < bPairs C at hp
    omega
  have shift (f : C → ℤ) : (∑ x : C, f (x+c)) = ∑ x : C, f x :=
    Equiv.sum_comp (Equiv.addRight c) f
  have lim_total : (∑ x : C, lim x) = 252 := by
    change (∑ x : C, limit38 (wt (cut c len x))) = 252
    rw [sum_cut hd c hn (by omega) len (fun y => limit38 (wt y)), hInst]
    change 2 * (∑ y : R, limit38 (wt y.val)) = 252
    rw [total]
    norm_num
  have price_total : (∑ x : C, price x) = 250 := by
    simp only [price, Finset.sum_add_distrib]
    rw [shift (fun x => cost (wt x.val)), hb, bc]
    norm_num
  have d_total : (∑ x : C, defect x) = 2 := by
    simp only [defect, Finset.sum_sub_distrib, lim_total, price_total]
    norm_num
  have dz (x : C) : 0 ≤ defect x := sub_nonneg.mpr (pair x).1
  have hself : c+c = 0 := by
    apply Subtype.ext
    funext i
    exact CharTwo.add_self_eq_zero (c.val i)
  have pc : p c = 0 := by
    apply hammingNorm_eq_zero.mp
    change wt (cut c len c) = 0
    rw [cut_weight, self_puncture]
    exact hammingNorm_zero
  have sym (x : C) : defect (x+c) = defect x := by
    have hh : x+c+c = x := by rw [add_assoc, hself, add_zero]
    simp only [defect, lim, price, hh, map_add, pc, add_zero]
    rw [add_comm (cost (wt (x+c).val))]
  have le1 (x : C) : defect x ≤ 1 := by
    have hne : x ≠ x+c := by
      intro e
      apply hn
      exact (add_left_cancel (show x+0=x+c by simpa using e)).symm
    have bound := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({x,x+c} : Finset C)) (fun y _ _ => dz y)
    change (∑ y ∈ ({x,x+c} : Finset C), defect y) ≤ ∑ y : C, defect y at bound
    rw [d_total] at bound
    simp [hne, sym] at bound
    omega
  have paired :
      (∑ x : C, (cubic x + cubic (x+c))) =
        ∑ x : C, (cubic38 (wt (p x)) + 80 * defect x) := by
    apply Finset.sum_congr rfl
    intro x _
    exact (pair x).2 (le1 x)
  have c_R := sum_on_weights R weights17 (weights_17_6_7 hr hm) cubic38
  have expand (f : ℕ → ℤ) :
      ∑ i ∈ weights17, f i = f 0 + f 7 + f 8 + f 11 + f 12 + f 15 + f 16 := by
    simp [weights17, add_assoc]
  rw [expand, count_zero, a7, a8, a11, a12, a15, a16] at c_R
  conv at c_R => rhs; norm_num [cubic38]
  have cb : (∑ x : C, cubic38 (wt (p x))) = 35552 := by
    change (∑ x : C, cubic38 (wt (cut c len x))) = 35552
    rw [sum_cut hd c hn (by omega) len (fun y => cubic38 (wt y)), hInst]
    change 2 * (∑ x : R, cubic38 (hammingNorm x.val)) = 35552
    rw [c_R]
    norm_num
  rw [Finset.sum_add_distrib, shift cubic, Finset.sum_add_distrib,
    ← Finset.mul_sum, d_total, cb] at paired
  have hcubic := macWilliams C 3
  change (∑ x : C, cubic x) = (2 : ℤ)^(rank C) * wordCount (dual C) 3 at hcubic
  rw [hk] at hcubic
  norm_num1 at paired hcubic
  omega

end BinaryD26
