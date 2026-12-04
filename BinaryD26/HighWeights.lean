import BinaryD26.Initial
import BinaryD26.Projection

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open Binary60.Distance14 (residual_exists)
open scoped BigOperators Classical
set_option maxRecDepth 4096

private theorem kraw_spike_values :
    kraw 55 0 3 = 26235 ∧ kraw 55 26 3 = -77 ∧ kraw 55 28 3 = 27 ∧
      kraw 55 30 3 = 115 ∧ kraw 55 52 3 = -18277 ∧ kraw 55 54 3 = -23373 := by
  decide

private theorem no_spike {C : BinaryCode 55} (hk : rank C = 7)
    (hd : HasMinDistanceAtLeast C 26) {w : ℕ} (hw : w = 52 ∨ w = 54)
    (hc : wordCount C w = 1) (support : ∀ x : C, wt x.val ∈ ({0,26,28,30,w} : Finset ℕ)) :
    False := by
  let s : Finset ℕ := {0,26,28,30,w}
  have hf := full55 hk hd
  have h0 := count_total C s support
  have h1 := first_on_weights hf s support
  have h2 := second_on_weights hf s support
  have h3 := mac_on_weights C s support 3
  have expand (f : ℕ → ℤ) : ∑ i ∈ s, f i = f 0 + f 26 + f 28 + f 30 + f w := by
    rcases hw with rfl | rfl <;> simp [s, add_assoc]
  rw [expand, hk, count_zero, hc] at h0 h1 h2 h3
  obtain ⟨k0, k26, k28, k30, k52, k54⟩ := kraw_spike_values
  rcases hw with rfl | rfl
  · rw [k0, k26, k28, k30, k52] at h3
    norm_num1 at h0 h1 h2 h3
    omega
  · rw [k0, k26, k28, k30, k54] at h3
    norm_num1 at h0 h1 h2 h3
    omega

theorem exclude54 {C : BinaryCode 55} (hk : rank C = 7)
    (hd : HasMinDistanceAtLeast C 26) (even : ∀ x : C, 2 ∣ wt x.val)
    (c : C) : wt c.val ≠ 54 := by
  intro hw
  have other (x : C) (hx : x ≠ c) : wt x.val ≤ 30 := by
    have h := other_weight hd hx
    omega
  have count := count_unique c hw (fun x hx => by
    by_contra hn
    have h := other x hn
    omega)
  apply no_spike hk hd (Or.inr rfl) count
  intro x
  by_cases hx : x = c
  · simp [hx, hw]
  have h := other x hx
  have test := weight_mem55 hk hd even x
  simp only [weights55, Finset.mem_insert, Finset.mem_singleton] at test ⊢
  omega

private theorem no_23_6_10_with_ones {R : BinaryCode 23} (hr : rank R = 6)
    (hd : HasMinDistanceAtLeast R 10) (u : R) (hones : u.val = 1) : False := by
  have wt_u : wt u.val = 23 := by simp [wt, hones, hammingNorm]
  have hn11 (x : R) (hx : wt x.val = 11) : False :=
    no_12_5_5 (residual_exists (k := 5) hr hd x hx (by decide) (by decide))
  have ws (x : R) : wt x.val ∈ ({0,10,13,23} : Finset ℕ) := by
    by_cases hx : x = 0
    · simp [hx, wt]
    by_cases he : x = u
    · simp [he, wt_u]
    have hlo := hd _ x.property (fun e => hx (Subtype.ext e))
    have hhi := hd _ (R.add_mem x.property u.property) (add_ne_zero_of_ne he)
    have hs := wt_add_ones x.val
    change 10 ≤ wt x.val at hlo
    rw [hones] at hhi
    change 10 ≤ wt (x.val+1) at hhi
    have ne11 : wt x.val ≠ 11 := hn11 x
    have ne12 : wt x.val ≠ 12 := by
      intro h
      apply hn11 (x+u)
      change wt (x.val+u.val) = 11
      rw [hones]
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hf : full R := by
    intro i h
    have hv := DFunLike.congr_fun h u
    change u.val i = 0 at hv
    simp [hones] at hv
  have unique := count_unique u wt_u (fun x hx =>
    Subtype.ext ((full_weight_eq_ones hx).trans hones.symm))
  let s : Finset ℕ := {0,10,13,23}
  have h0 := count_total R s ws
  have h1 := first_on_weights hf s ws
  have h2 := second_on_weights hf s ws
  have expand (f : ℕ → ℤ) : ∑ i ∈ s, f i = f 0 + f 10 + f 13 + f 23 := by
    simp [s, add_assoc]
  rw [expand, hr, count_zero, unique] at h0 h1 h2
  norm_num1 at h0 h1 h2
  omega

private theorem no_52_and_32 {C : BinaryCode 55} (hk : rank C = 7)
    (hd : HasMinDistanceAtLeast C 26) (a c : C) (ha : wt a.val = 52)
    (hc : wt c.val = 32) : False := by
  have hn : c ≠ 0 := by rintro rfl; simp [wt] at hc
  have len : wt c.val + 23 = 55 := by omega
  let p := cut c len
  have hr : rank p.range = 6 := cut_rank hk hd c hn (by omega) len
  have hm : HasMinDistanceAtLeast p.range 10 := by
    have h := cut_dist hd c len
    rw [hc] at h
    exact h
  let u : p.range := ⟨p a, a, rfl⟩
  have hpair := cut_pair c len a
  change wt a.val + wt (a.val + c.val) = wt c.val + 2 * wt u.val at hpair
  have hne : a ≠ c := by intro h; rw [h, hc] at ha; omega
  have hlo := hd _ (C.add_mem a.property c.property) (add_ne_zero_of_ne hne)
  change 26 ≤ wt (a.val+c.val) at hlo
  have hhi := wt_le_length u
  exact no_23_6_10_with_ones hr hm u (full_weight_eq_ones (by omega))

theorem exclude52 {C : BinaryCode 55} (hk : rank C = 7)
    (hd : HasMinDistanceAtLeast C 26) (even : ∀ x : C, 2 ∣ wt x.val)
    (c : C) : wt c.val ≠ 52 := by
  intro hw
  have other (x : C) (hx : x ≠ c) : wt x.val ≤ 32 := by
    have h := other_weight hd hx
    omega
  have count := count_unique c hw (fun x hx => by
    by_contra hn
    have h := other x hn
    omega)
  apply no_spike hk hd (Or.inl rfl) count
  intro x
  by_cases hx : x = c
  · simp [hx, hw]
  have h := other x hx
  have h32 : wt x.val ≠ 32 := fun hx => no_52_and_32 hk hd c x hw hx
  have test := weight_mem55 hk hd even x
  simp only [weights55, Finset.mem_insert, Finset.mem_singleton] at test ⊢
  omega

end BinaryD26
