import BinaryD26.SmallCodes

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open Binary60.Distance14 (compressed residual_exists)
open scoped BigOperators Classical
set_option maxRecDepth 4096

theorem full55 {C : BinaryCode 55} (hk : rank C = 7)
    (hd : HasMinDistanceAtLeast C 26) : full C := by
  apply full_of_effective
  have hl := effective_le C
  by_contra hn
  obtain ⟨E, he, hm⟩ := compressed (N := 54) hk hd (by omega)
  obtain ⟨x, hx⟩ := exists_weight_eq he hm (by decide)
  exact Binary58.no28 (residual_exists (k := 6) he hm x hx (by decide) (by decide))

def weights55 : Finset ℕ := {0,26,28,30,32,36,38,40,44,48,52,54}

theorem weight_mem55 {C : BinaryCode 55} (hk : rank C = 7)
    (hd : HasMinDistanceAtLeast C 26) (even : ∀ x : C, 2 ∣ wt x.val)
    (x : C) : wt x.val ∈ weights55 := by
  by_cases hx : x = 0
  · simp [hx, weights55, wt]
  have lo := hd _ x.property (fun h => hx (Subtype.ext h))
  change 26 ≤ wt x.val at lo
  have hi := wt_le_length x
  have basic (hw : wt x.val < 52) :
      g 6 (26 - wt x.val / 2) + wt x.val ≤ 55 :=
    (residual_bound (k := 6) hk hd x hx hw).trans (effective_le C)
  have strong (hw : wt x.val < 52) (hlo : 3 ≤ 26 - wt x.val / 2) :
      g 6 (26 - wt x.val / 2) + 1 + wt x.val ≤ 55 := by
    obtain ⟨R, hr, dr⟩ := residual_exists (k := 6) hk hd x rfl (by omega) hw
    have bound := dim6_lower_bound hr dr hlo (by omega)
    omega
  have test : ∀ i : Fin 56, 26 ≤ i.val → 2 ∣ i.val →
      (i.val < 52 → g 6 (26-i.val/2) + i.val ≤ 55) →
      (i.val < 52 → 3 ≤ 26-i.val/2 → g 6 (26-i.val/2) + 1 + i.val ≤ 55) →
      i.val ∈ weights55 := by decide
  exact test ⟨_, Nat.lt_succ_of_le hi⟩ lo (even x) basic strong

theorem add_ne_zero_of_ne {n : ℕ} {C : BinaryCode n} {x y : C} (h : x ≠ y) :
    x.val + y.val ≠ 0 := by
  intro hz
  apply h
  apply Subtype.ext
  funext i
  have bits : ∀ a b : F, a + b = 0 → a = b := by decide
  exact bits _ _ (congrFun hz i)

theorem weight_triangle_bound {n : ℕ} (x y : Word n) :
    wt x + wt y + wt (x+y) ≤ 2*n := by
  simp only [norm_eq_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  have bits : ∀ a b : F, a.val + b.val + (a+b).val ≤ 2 := by decide
  calc
    _ ≤ ∑ _ : Fin n, (2 : ℕ) := Finset.sum_le_sum (fun i _ => bits (x i) (y i))
    _ = 2*n := by simp [mul_comm]

theorem other_weight {C : BinaryCode 55} (hd : HasMinDistanceAtLeast C 26)
    {c x : C} (h : x ≠ c) : wt x.val + wt c.val ≤ 84 := by
  have hsum := weight_triangle_bound x.val c.val
  have lo := hd _ (C.add_mem x.property c.property) (add_ne_zero_of_ne h)
  change 26 ≤ wt (x.val+c.val) at lo
  omega

theorem count_unique {n w : ℕ} {C : BinaryCode n} (x : C) (hx : wt x.val = w)
    (unique : ∀ y : C, wt y.val = w → y = x) : wordCount C w = 1 := by
  have eq : (Finset.univ.filter fun y : C => hammingNorm y.val = w) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨unique y, fun h => h.symm ▸ hx⟩
  unfold wordCount
  rw [eq, Finset.card_singleton]

 
def excess (w : ℕ) : ℤ := if w = 0 then 0 else ((w : ℤ) - 26) / 2

def cost (w : ℕ) : ℤ := excess w * (excess w - 1) / 2

theorem budgets {C : BinaryCode 55} (hk : rank C = 7)
    (hd : HasMinDistanceAtLeast C 26) (even : ∀ x : C, 2 ∣ wt x.val) :
    (∑ x : C, excess (wt x.val)) = 109 ∧
      (∑ x : C, cost (wt x.val)) = 117 + 8 * bPairs C := by
  have fullC := full55 hk hd
  have hs := weight_mem55 hk hd even
  have h0 := count_total C weights55 hs
  have h1 := first_on_weights fullC weights55 hs
  have h2 := second_on_weights fullC weights55 hs
  have expand (f : ℕ → ℤ) : ∑ i ∈ weights55, f i =
      f 0 + f 26 + f 28 + f 30 + f 32 + f 36 + f 38 + f 40 + f 44 + f 48 + f 52 + f 54 := by
    simp [weights55, add_assoc]
  rw [expand, hk, count_zero] at h0 h1 h2
  constructor
  · rw [sum_on_weights C weights55 hs, expand, count_zero]
    norm_num [excess] at h0 h1 ⊢
    omega
  · rw [sum_on_weights C weights55 hs, expand, count_zero]
    norm_num [cost, excess] at h0 h1 h2 ⊢
    omega

 
theorem no_if_low_weights {C : BinaryCode 55} (hk : rank C = 7)
    (hd : HasMinDistanceAtLeast C 26) (even : ∀ x : C, 2 ∣ wt x.val)
    (low : ∀ x : C, wt x.val ≤ 32) : False := by
  let s : Finset ℕ := {0,26,28,30,32}
  have support (x : C) : wt x.val ∈ s := by
    have hx := weight_mem55 hk hd even x
    have hl := low x
    simp only [weights55, s, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    omega
  have h := budgets hk hd even
  have h1 := h.1
  have h2 := h.2
  have expand (f : ℕ → ℤ) : ∑ i ∈ s, f i = f 0 + f 26 + f 28 + f 30 + f 32 := by
    simp [s, add_assoc]
  rw [sum_on_weights C s support, expand] at h1 h2
  have bp : 0 ≤ bPairs C := by
    unfold bPairs
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split <;> omega))
  norm_num [cost, excess] at h1 h2
  omega

end BinaryD26
