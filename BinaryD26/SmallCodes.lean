import BinaryD26.Basic

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open Binary60.Distance14 (ball_bound compressed residual_exists)
open scoped BigOperators Classical

 
theorem no_8_5_3 : NoCode 8 5 3 := by
  rintro ⟨C, hk, hd⟩
  have h := ball_bound C hd
  rw [show rank C = 5 from hk] at h
  norm_num at h

 
theorem no_12_5_5 : NoCode 12 5 5 := by
  rintro ⟨C, hk, hd⟩
  obtain ⟨E, he, hm, even⟩ := parity_extension hk hd
  change rank E = 5 at he
  change HasMinDistanceAtLeast E 6 at hm
  have fullE := full_at_griesmer he hm (by decide)
  have pairsE := pairs_zero (unequal_columns (k := 4) he hm (by decide))
  let s : Finset ℕ := {0,6,8,12}
  have weights (x : E) : wt x.val ∈ s := by
    by_cases hx : x = 0
    · simp [hx, s, wt]
    have lo := hm _ x.property (fun h => hx (Subtype.ext h))
    have hi := wt_le_length x
    have hn : wt x.val ≠ 10 := by
      intro hw
      have hb := residual_bound (k := 4) he hm x hx (by omega)
      rw [hw] at hb
      have hlen := effective_le E
      norm_num [g] at hb
      omega
    have hp := even x
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    change 6 ≤ wt x.val at lo
    omega
  have h0 := count_total E s weights
  have h1 := first_on_weights fullE s weights
  have h2 := second_on_weights fullE s weights
  have expand (f : ℕ → ℤ) : ∑ i ∈ s, f i = f 0 + f 6 + f 8 + f 12 := by
    simp [s, add_assoc]
  rw [expand, he] at h0 h1 h2
  rw [pairsE, count_zero] at h2
  rw [count_zero] at h0 h1
  norm_num1 at h0 h1 h2
  omega

 
theorem weights_16_5_8 {E : BinaryCode 16} (he : rank E = 5) (hm : HasMinDistanceAtLeast E 8)
    (even : ∀ x : E, 2 ∣ wt x.val) (x : E) : wt x.val ∈ ({0,8,16} : Finset ℕ) := by
  by_cases hx : x = 0
  · simp [hx, wt]
  have lo := hm _ x.property (fun h => hx (Subtype.ext h))
  have hi := wt_le_length x
  have test : ∀ i : Fin 17, 8 ≤ i.val → 2 ∣ i.val →
      (i.val < 16 → g 4 (8 - i.val / 2) + i.val ≤ 16) →
      i.val ∈ ({0,8,16} : Finset ℕ) := by decide
  exact test ⟨_, Nat.lt_succ_of_le hi⟩ lo (even x)
    (fun h => (residual_bound (k := 4) he hm x hx h).trans (effective_le E))

theorem even_16_5_8 {E : BinaryCode 16} (he : rank E = 5) (hm : HasMinDistanceAtLeast E 8)
    (even : ∀ x : E, 2 ∣ wt x.val) :
    wordCount E 8 = 30 ∧ wordCount E 16 = 1 := by
  let s : Finset ℕ := {0,8,16}
  have hf := full_at_griesmer he hm (by decide)
  have h0 := count_total E s (weights_16_5_8 he hm even)
  have h1 := first_on_weights hf s (weights_16_5_8 he hm even)
  have expand (f : ℕ → ℤ) : ∑ i ∈ s, f i = f 0 + f 8 + f 16 := by
    simp [s, add_assoc]
  rw [expand, he, count_zero] at h0 h1
  norm_num1 at h0 h1
  constructor <;> omega

private theorem no_puncture {n k d : ℕ} (hd : 2 ≤ d) (h : NoCode n k (d-1)) :
    NoCode (n+1) k d := by
  rintro ⟨C, hk, hm⟩
  exact h (puncture_one hk hm hd ⟨0, Nat.zero_lt_succ n⟩)

private theorem no_residual {n k d : ℕ} (h : n < g (k+1) (d+1)) (hp : 0 < d)
    (nr : NoCode (n-d) k (d-d/2)) : NoCode n (k+1) d := by
  rintro ⟨C, hk, hd⟩
  obtain ⟨x, hx⟩ := exists_weight_eq hk hd h
  exact nr (residual_exists hk hd x hx hp (by omega))

private theorem no_9_6_3 : NoCode 9 6 3 := by
  rintro ⟨C, hk, hd⟩
  have h := ball_bound C hd
  rw [show rank C = 6 from hk] at h
  norm_num at h

 

theorem dim6_no_griesmer (d : ℕ) (lo : 3 ≤ d) (hi : d ≤ 14) :
    NoCode (g 6 d) 6 d := by
  interval_cases d
  · exact no_9_6_3
  · exact no_puncture (by decide) no_9_6_3
  · exact no_residual (by decide) (by decide) no_8_5_3
  · exact no_residual (by decide) (by decide) no_8_5_3
  · exact no_residual (by decide) (by decide)
      (no_puncture (n := 8) (d := 4) (by decide) no_8_5_3)
  · exact no_residual (by decide) (by decide)
      (no_puncture (n := 8) (d := 4) (by decide) no_8_5_3)
  · exact no_residual (by decide) (by decide) no_12_5_5
  · exact no_residual (by decide) (by decide) no_12_5_5
  · exact no_residual (by decide) (by decide)
      (no_puncture (n := 12) (d := 6) (by decide) no_12_5_5)
  · exact no_residual (by decide) (by decide)
      (no_puncture (n := 12) (d := 6) (by decide) no_12_5_5)
  · exact Binary58.no28
  · exact Binary58.no29

theorem dim6_lower_bound {n d : ℕ} {C : BinaryCode n} (hk : rank C = 6)
    (hd : HasMinDistanceAtLeast C d) (hlo : 3 ≤ d) (hhi : d ≤ 14) :
    g 6 d + 1 ≤ n := by
  have h := griesmer_length hk hd
  by_contra! hn
  have eq : n = g 6 d := by omega
  subst n
  exact dim6_no_griesmer d hlo hhi ⟨C, hk, hd⟩

end BinaryD26
