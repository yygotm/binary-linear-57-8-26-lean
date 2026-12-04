import BinaryD26.Initial
import BinaryD26.Fibers
import BinaryD26.ParityCheck

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

private theorem weights_7_6_2 {R : BinaryCode 7} (hr : rank R = 6)
    (hd : HasMinDistanceAtLeast R 2) (x : R) :
    wt x.val ∈ ({0,2,4,6} : Finset ℕ) := by
  have he := even_codim_one (by omega : rank R + 1 = 7) hd x
  have hh := wt_le_length x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem count_7_6_2 {R : BinaryCode 7} (hr : rank R = 6)
    (hd : HasMinDistanceAtLeast R 2) :
    wordCount R 2 = 21 ∧ wordCount R 4 = 35 ∧ wordCount R 6 = 7 := by
  have hf := full_at_griesmer hr hd (by decide)
  have dup := pairs_zero (unequal_columns (k := 5) hr hd (by decide))
  let s : Finset ℕ := {0,2,4,6}
  have h0 := count_total R s (weights_7_6_2 hr hd)
  have h1 := first_on_weights hf s (weights_7_6_2 hr hd)
  have h2 := second_on_weights hf s (weights_7_6_2 hr hd)
  have expand (f : ℕ → ℤ) : ∑ i ∈ s, f i = f 0 + f 2 + f 4 + f 6 := by
    simp [s, add_assoc]
  rw [expand, hr, count_zero] at h0 h1 h2
  rw [dup] at h2
  norm_num1 at h0 h1 h2
  constructor
  · omega
  · constructor <;> omega

private def bound48 (r : ℕ) : ℤ := if r = 0 then 2304 else if r = 2 then 0 else 16

theorem exclude48 {C : BinaryCode 55} (hk : rank C = 7)
    (hd : HasMinDistanceAtLeast C 26) (even : ∀ x : C, 2 ∣ wt x.val)
    (c : C) : wt c.val ≠ 48 := by
  intro hw
  have hn : c ≠ 0 := by rintro rfl; simp [wt] at hw
  have len : wt c.val + 7 = 55 := by omega
  let p := cut c len
  let R := p.range
  have hr : rank R = 6 := cut_rank hk hd c hn (by omega) len
  have hm : HasMinDistanceAtLeast R 2 := by
    have h := cut_dist hd c len
    rw [hw] at h
    exact h
  have cut_c : wt (p c) = 0 := by
    change wt (cut c len c) = 0
    rw [cut_weight, self_puncture]
    exact hammingNorm_zero
  have sq (x : C) : (signed (inside c.val) x.val)^2 ≤ bound48 (wt (p x)) := by
    rw [signed_inside]
    by_cases h0 : x = 0
    · subst x
      simp [bound48, hw]
    by_cases hc : x = c
    · subst x
      have hself : c.val + c.val = 0 := by
        funext i
        exact CharTwo.add_self_eq_zero (c.val i)
      rw [hself, cut_c, hw]
      norm_num [bound48, wt, hammingNorm_zero]
    have hne : x + c ≠ c := fun h => h0 (add_right_cancel (show x+c=0+c by simpa using h))
    have hxlo := hd _ x.property (fun e => h0 (Subtype.ext e))
    have hylo := hd _ (C.add_mem x.property c.property) (add_ne_zero_of_ne hc)
    change 26 ≤ wt x.val at hxlo
    change 26 ≤ wt (x.val+c.val) at hylo
    have hxhi := other_weight hd hc
    have hyhi := other_weight hd hne
    change wt (x.val+c.val) + wt c.val ≤ 84 at hyhi
    have hxw := weight_mem55 hk hd even x
    have hyw := weight_mem55 hk hd even (x+c)
    change wt (x.val+c.val) ∈ weights55 at hyw
    have hpair := cut_pair c len x
    change wt x.val + wt (x.val+c.val) = wt c.val + 2 * wt (p x) at hpair
    have hwR := weights_7_6_2 hr hm (⟨p x, x, rfl⟩ : R)
    change wt (p x) ∈ ({0,2,4,6} : Finset ℕ) at hwR
    simp only [weights55, Finset.mem_insert, Finset.mem_singleton] at hxw hyw hwR
    by_cases h2 : wt (p x) = 2
    · have e : wt x.val = wt (x.val+c.val) := by omega
      rw [e, h2]
      simp [bound48]
    · have hz : wt (p x) ≠ 0 := by omega
      have hh : -4 ≤ (wt (x.val+c.val) : ℤ) - wt x.val ∧
          (wt (x.val+c.val) : ℤ) - wt x.val ≤ 4 := by omega
      simp only [bound48, hz, h2, ite_false]
      have hp := mul_nonneg (sub_nonneg.mpr hh.2)
        (show (0 : ℤ) ≤ 4 + ((wt (x.val+c.val) : ℤ) - wt x.val) by omega)
      nlinarith
  have upper := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => sq x)
  change (∑ x : C, (signed (inside c.val) x.val)^2) ≤
    ∑ x : C, bound48 (wt (cut c len x)) at upper
  rw [sum_cut hd c hn (by omega) len (fun y => bound48 (wt y))] at upper
  let s : Finset ℕ := {0,2,4,6}
  have sumR := sum_on_weights R s (weights_7_6_2 hr hm) bound48
  have hInst : p.fintypeRange = Subtype.fintype (fun y => y ∈ R) := Subsingleton.elim _ _
  rw [hInst] at upper
  rw [sumR] at upper
  have expand (f : ℕ → ℤ) : ∑ i ∈ s, f i = f 0 + f 2 + f 4 + f 6 := by
    simp [s, add_assoc]
  obtain ⟨a2, a4, a6⟩ := count_7_6_2 hr hm
  rw [expand, count_zero, a2, a4, a6] at upper
  norm_num [bound48] at upper
  have lower := signed_inside_lower c
  rw [hk, hw] at lower
  norm_num1 at lower
  omega

end BinaryD26
