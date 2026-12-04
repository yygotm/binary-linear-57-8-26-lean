import BinaryD26.Weight38

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open Binary60.Distance14 (residual_exists)
open scoped BigOperators Classical
set_option maxRecDepth 4096

private def weights15 : Finset ℕ := {0,6,8,9,10,12,13,14,15}

private theorem weights_15_6_6 {R : BinaryCode 15} (hr : rank R = 6)
    (hd : HasMinDistanceAtLeast R 6) (x : R) : wt x.val ∈ weights15 := by
  by_cases hx : x = 0
  · simp [weights15, hx, wt]
  have hlo := hd _ x.property (fun e => hx (Subtype.ext e))
  change 6 ≤ wt x.val at hlo
  have hhi := wt_le_length x
  have hn7 : wt x.val ≠ 7 := by
    intro hw
    exact no_8_5_3 (residual_exists (k := 5) hr hd x hw (by decide) (by decide))
  have hn11 : wt x.val ≠ 11 := by
    intro hw
    exact no_of_griesmer (by decide : 4 < g 5 1)
      (residual_exists (k := 5) hr hd x hw (by decide) (by decide))
  simp only [weights15, Finset.mem_insert, Finset.mem_singleton]
  omega

private def limit40 (r : ℕ) : ℤ :=
  if r=0 then 21 else if r=8 then 1 else if r=9 then 3 else if r=10 then 3
  else if r=12 then 10 else if r=13 then 21 else if r=14 then 21 else if r=15 then 22 else 0

private theorem budget_15_6_6 {R : BinaryCode 15} (hr : rank R = 6)
    (hd : HasMinDistanceAtLeast R 6) : (∑ x : R, limit40 (wt x.val)) ≤ 114 := by
  have hf := full_of_shorter_noCode hr hd (dim6_no_griesmer 6 (by decide) (by decide))
  have proj : ∀ i j : Fin 15, i ≠ j → column R i ≠ column R j := by
    intro i j hne he
    obtain ⟨K, hk, hm⟩ := shorten_equal_columns (m := 13) (k := 5) hr hd hf hne he (by decide)
    exact no_12_5_5 (puncture_one hk hm (by decide) 0)
  have pairs := pairs_zero proj
  have support := weights_15_6_6 hr hd
  have a13 := count_le_one_of_close hd (by decide : 2*15 < 6+2*13)
  have a14 := count_le_one_of_close hd (by decide : 2*15 < 6+2*14)
  have a15 := count_le_one_of_close hd (by decide : 2*15 < 6+2*15)
  have excl := no_two_close_weights hd (by decide : 2*15 < 6+12+14) (by decide)
  have h0 := count_total R weights15 support
  have h1 := first_on_weights hf weights15 support
  have h2 := second_on_weights hf weights15 support
  have hsum := sum_on_weights R weights15 support limit40
  change (∑ x : R, limit40 (wt x.val)) = _ at hsum
  have expand (f : ℕ → ℤ) :
      ∑ i ∈ weights15, f i = f 0 + f 6 + f 8 + f 9 + f 10 + f 12 + f 13 + f 14 + f 15 := by
    simp [weights15, add_assoc]
  rw [expand, hr, count_zero] at h0 h1 h2
  rw [pairs] at h2
  rw [hsum, expand, count_zero]
  norm_num [limit40] at h0 h1 h2 ⊢
  by_cases hpar : parityColumn R = 0
  · have zeroOdd (w : ℕ) (hodd : ¬2 ∣ w) : wordCount R w = 0 := by
      by_contra hz
      obtain ⟨x, hx⟩ := count_pos.mp (Nat.pos_of_ne_zero hz)
      have h := oddIndicator_eq x
      change wt x.val = w at hx
      rw [hx, hpar] at h
      simp [oddIndicator, hodd] at h
    have z9 := zeroOdd 9 (by decide)
    have z13 := zeroOdd 13 (by decide)
    have z15 := zeroOdd 15 (by decide)
    rcases excl with h12 | h14 <;> omega
  · obtain ⟨odd_mass, odd_wt⟩ := odd_moments_rank6 hr hpar
    rw [sum_on_weights R weights15 support oddIndicator, expand, count_zero] at odd_mass
    rw [sum_on_weights R weights15 support (fun w => oddIndicator w * (w : ℤ)),
      expand, count_zero] at odd_wt
    norm_num [oddIndicator] at odd_mass odd_wt
    omega

theorem exclude40 {C : BinaryCode 55} (hk : rank C = 7)
    (hd : HasMinDistanceAtLeast C 26) (even : ∀ x : C, 2 ∣ wt x.val)
    (c : C) : wt c.val ≠ 40 := by
  intro hw
  have hn : c ≠ 0 := by rintro rfl; simp [wt] at hw
  have len : wt c.val + 15 = 55 := by omega
  let p := cut c len
  let R := p.range
  let _ : Fintype R := Subtype.fintype (fun y => y ∈ R)
  have hr : rank R = 6 := cut_rank hk hd c hn (by omega) len
  have hm : HasMinDistanceAtLeast R 6 := by
    have h := cut_dist hd c len
    rw [hw] at h
    exact h
  let s : Finset ℕ := {0,26,28,30,32,36,40}
  have support (x : C) : wt x.val ∈ s := by
    by_cases hxc : x = c
    · simp [hxc, hw, s]
    have hwt := weight_mem55 hk hd even x
    have hb := other_weight hd hxc
    have h44 := exclude44 hk hd even x
    have h38 := exclude38 hk hd even x
    simp only [weights55, s, Finset.mem_insert, Finset.mem_singleton] at hwt ⊢
    omega
  have table : ∀ a b : s, 40 ≤ a.val+b.val → (a.val+b.val-40)/2 ∈ weights15 →
      cost a.val + cost b.val ≤ limit40 ((a.val+b.val-40)/2) := by decide
  have pair (x : C) :
      cost (wt x.val) + cost (wt (x+c).val) ≤ limit40 (wt (p x)) := by
    have hpair := cut_pair c len x
    change wt x.val + wt (x+c).val = wt c.val + 2 * wt (p x) at hpair
    have r : (wt x.val + wt (x+c).val - 40)/2 = wt (p x) := by omega
    have hlo : 40 ≤ wt x.val + wt (x+c).val := by omega
    have hmem := weights_15_6_6 hr hm (⟨p x,x,rfl⟩ : R)
    change wt (p x) ∈ weights15 at hmem
    have h := table ⟨_, support x⟩ ⟨_, support (x+c)⟩
    dsimp only at h
    rw [r] at h
    exact h hlo hmem
  have upper := cut_pair_budget hd c hn (by omega) len
    (fun x => cost (wt x)) (fun y => limit40 (wt y)) pair
  have hInst : p.fintypeRange = Subtype.fintype (fun y => y ∈ R) := Subsingleton.elim _ _
  rw [hInst] at upper
  have hi := le_trans upper (budget_15_6_6 hr hm)
  change (∑ x : C, cost (wt x.val)) ≤ 114 at hi
  rw [(budgets hk hd even).2] at hi
  have bp := bPairs_nonneg C
  omega

end BinaryD26
