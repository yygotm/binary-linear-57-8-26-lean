import BinaryD26.Fibers
import BinaryD26.OddMoments
import BinaryD26.Shortening

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open Binary60.Distance14 (residual_exists)
open scoped BigOperators Classical
set_option maxRecDepth 4096

private def weights11 : Finset ℕ := {0,4,5,6,8,9,10,11}

private theorem weights_11_6_4 {R : BinaryCode 11} (hr : rank R = 6)
    (hd : HasMinDistanceAtLeast R 4) (x : R) : wt x.val ∈ weights11 := by
  by_cases hx : x = 0
  · simp [weights11, hx, wt]
  have hlo := hd _ x.property (fun e => hx (Subtype.ext e))
  change 4 ≤ wt x.val at hlo
  have hhi := wt_le_length x
  have hn : wt x.val ≠ 7 := by
    intro hw
    exact no_of_griesmer (by decide : 4 < g 5 1)
      (residual_exists (k := 5) hr hd x hw (by decide) (by decide))
  simp only [weights11, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem count_nines_11 {R : BinaryCode 11} (hd : HasMinDistanceAtLeast R 4) :
    wordCount R 9 ≤ 5 := by
  let xs := Finset.univ.filter (fun x : R => wt x.val = 9)
  let zeros (x : R) := outside x.val
  have card (x : R) (hx : x ∈ xs) : (zeros x).card = 2 := by
    have ho := outside_card x.val
    have hw := (Finset.mem_filter.mp hx).2
    change (zeros x).card + wt x.val = 11 at ho
    omega
  have pairwise : (xs : Set R).PairwiseDisjoint zeros := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi hj
    have xz : x.val i = 0 := (Finset.mem_filter.mp hi).2
    have yz : y.val i = 0 := (Finset.mem_filter.mp hj).2
    have hxw := (Finset.mem_filter.mp hx).2
    have hyw := (Finset.mem_filter.mp hy).2
    have hx' := wt_add_ones x.val
    have hy' := wt_add_ones y.val
    have hadd : (x.val+1)+(y.val+1) = x.val+y.val := by
      funext i
      have bit : ∀ a b : F, (a+1)+(b+1) = a+b := by decide
      exact bit _ _
    have hw := weight_add (x.val+1) (y.val+1)
    rw [hadd] at hw
    change wt (x.val+y.val) + 2 * overlap (x.val+1) (y.val+1) =
      wt (x.val+1) + wt (y.val+1) at hw
    have hmin := hd _ (R.add_mem x.property y.property) (add_ne_zero_of_ne hxy)
    change 4 ≤ wt (x.val+y.val) at hmin
    have term : (((x.val+1) i) * ((y.val+1) i)).val ≤ overlap (x.val+1) (y.val+1) :=
      Finset.single_le_sum (f := fun j => (((x.val+1) j) * ((y.val+1) j)).val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have term_one : (((x.val+1) i) * ((y.val+1) i)).val = 1 := by
      have hbit : ((x.val+1) i) * ((y.val+1) i) = 1 := by simp [xz, yz]
      rw [hbit]
      decide
    rw [term_one] at term
    omega
  have total : (xs.biUnion zeros).card = xs.card * 2 := by
    rw [Finset.card_biUnion pairwise]
    calc
      _ = ∑ _ ∈ xs, (2 : ℕ) := Finset.sum_congr rfl card
      _ = _ := by simp
  have upper := Finset.card_le_univ (xs.biUnion zeros)
  rw [total, Fintype.card_fin] at upper
  change xs.card ≤ 5
  omega

private def limit44 (r : ℕ) : ℤ :=
  if r=0 then 36 else if r=6 then 1 else if r=8 then 3 else if r=9 then 10
  else if r=10 then 15 else if r=11 then 21 else 0

private theorem budget_11_6_4 {R : BinaryCode 11} (hr : rank R = 6)
    (hd : HasMinDistanceAtLeast R 4) : (∑ x : R, limit44 (wt x.val)) < 117 := by
  have hf := full_of_shorter_noCode hr hd (dim6_no_griesmer 4 (by decide) (by decide))
  have proj : ∀ i j : Fin 11, i ≠ j → column R i ≠ column R j := by
    intro i j hne he
    obtain ⟨K, hk, hm⟩ := shorten_equal_columns (m := 9) (k := 5) hr hd hf hne he (by decide)
    exact no_8_5_3 (puncture_one hk hm (by decide) 0)
  have pairs := pairs_zero proj
  have support := weights_11_6_4 hr hd
  have a9 := count_nines_11 hd
  have a10 := count_le_one_of_close hd (by decide : 2*11 < 4+2*10)
  have a11 := count_le_one_of_close hd (by decide : 2*11 < 4+2*11)
  have excl := no_two_close_weights hd (by decide : 2*11 < 4+9+10) (by decide)
  have h0 := count_total R weights11 support
  have h1 := first_on_weights hf weights11 support
  have h2 := second_on_weights hf weights11 support
  have hsum := sum_on_weights R weights11 support limit44
  change (∑ x : R, limit44 (wt x.val)) = _ at hsum
  have expand (f : ℕ → ℤ) :
      ∑ i ∈ weights11, f i = f 0 + f 4 + f 5 + f 6 + f 8 + f 9 + f 10 + f 11 := by
    simp [weights11, add_assoc]
  rw [expand, hr, count_zero] at h0 h1 h2
  rw [pairs] at h2
  rw [hsum, expand, count_zero]
  norm_num [limit44] at h0 h1 h2 ⊢
  by_cases hpar : parityColumn R = 0
  · have zeroOdd (w : ℕ) (hodd : ¬2 ∣ w) : wordCount R w = 0 := by
      by_contra hz
      obtain ⟨x, hx⟩ := count_pos.mp (Nat.pos_of_ne_zero hz)
      have h := oddIndicator_eq x
      change wt x.val = w at hx
      rw [hx, hpar] at h
      simp [oddIndicator, hodd] at h
    have z5 := zeroOdd 5 (by decide)
    have z9 := zeroOdd 9 (by decide)
    have z11 := zeroOdd 11 (by decide)
    omega
  · obtain ⟨odd_mass, odd_wt⟩ := odd_moments_rank6 hr hpar
    rw [sum_on_weights R weights11 support oddIndicator, expand, count_zero] at odd_mass
    rw [sum_on_weights R weights11 support (fun w => oddIndicator w * (w : ℤ)),
      expand, count_zero] at odd_wt
    norm_num [oddIndicator] at odd_mass odd_wt
    rcases excl with h9 | h10 <;> omega

theorem exclude44 {C : BinaryCode 55} (hk : rank C = 7)
    (hd : HasMinDistanceAtLeast C 26) (even : ∀ x : C, 2 ∣ wt x.val)
    (c : C) : wt c.val ≠ 44 := by
  intro hw
  have hn : c ≠ 0 := by rintro rfl; simp [wt] at hw
  have len : wt c.val + 11 = 55 := by omega
  let p := cut c len
  let R := p.range
  have hr : rank R = 6 := cut_rank hk hd c hn (by omega) len
  have hm : HasMinDistanceAtLeast R 4 := by
    have h := cut_dist hd c len
    rw [hw] at h
    exact h
  have cut_c : wt (p c) = 0 := by
    change wt (cut c len c) = 0
    rw [cut_weight, self_puncture]
    exact hammingNorm_zero
  let s : Finset ℕ := {26,28,30,32,36,38,40}
  have check : ∀ a b : s, 44 ≤ a.val+b.val → (a.val+b.val-44)/2 ∈ weights11 →
      cost a.val + cost b.val ≤ limit44 ((a.val+b.val-44)/2) := by decide
  have support (x : C) (hx : x ≠ 0) (hxc : x ≠ c) : wt x.val ∈ s := by
    have hwt := weight_mem55 hk hd even x
    have hb := other_weight hd hxc
    have lo := hd _ x.property (fun e => hx (Subtype.ext e))
    change 26 ≤ wt x.val at lo
    simp only [weights55, s, Finset.mem_insert, Finset.mem_singleton] at hwt ⊢
    omega
  have lift (x : C) : cost (wt x.val) + cost (wt (x+c).val) ≤ limit44 (wt (p x)) := by
    by_cases hx : x = 0
    · subst x
      simp [hw, cost, excess, limit44]
    by_cases hxc : x = c
    · subst x
      have hself : c+c = 0 := by
        apply Subtype.ext
        funext i
        exact CharTwo.add_self_eq_zero (c.val i)
      rw [hself, cut_c, hw]
      norm_num [wt, cost, excess, limit44]
    have hne : x+c ≠ c := fun h => hx (add_right_cancel (show x+c=0+c by simpa using h))
    have hxcn : x+c ≠ 0 := fun h => add_ne_zero_of_ne hxc (congrArg Subtype.val h)
    have hpair := cut_pair c len x
    change wt x.val + wt (x+c).val = wt c.val + 2 * wt (p x) at hpair
    have wtCut : (wt x.val + wt (x+c).val - 44)/2 = wt (p x) := by omega
    have hlo : 44 ≤ wt x.val + wt (x+c).val := by omega
    have hmem := weights_11_6_4 hr hm (⟨p x,x,rfl⟩ : R)
    change wt (p x) ∈ weights11 at hmem
    have h := check ⟨_, support x hx hxc⟩ ⟨_, support (x+c) hxcn hne⟩
    change 44 ≤ wt x.val + wt (x+c).val →
      (wt x.val + wt (x+c).val - 44)/2 ∈ weights11 →
      cost (wt x.val) + cost (wt (x+c).val) ≤
        limit44 ((wt x.val + wt (x+c).val - 44)/2) at h
    rw [wtCut] at h
    exact h hlo hmem
  have upper := cut_pair_budget hd c hn (by omega) len
    (fun x => cost (wt x)) (fun y => limit44 (wt y)) lift
  have lower := (budgets hk hd even).2
  have budget := budget_11_6_4 hr hm
  have hInst : p.fintypeRange = Subtype.fintype (fun y => y ∈ R) := Subsingleton.elim _ _
  rw [hInst] at upper
  have hi := lt_of_le_of_lt upper budget
  change (∑ x : C, cost (wt x.val)) < 117 at hi
  rw [lower] at hi
  have bp : 0 ≤ bPairs C := by
    unfold bPairs
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split <;> omega))
  omega

end BinaryD26
