import BinaryD26.Initial

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

def oddIndicator (w : ℕ) : ℤ := if 2 ∣ w then 0 else 1

def parityColumn {n : ℕ} (C : BinaryCode n) : C →+ F where
  toFun x := ∑ i, x.val i
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

theorem parityColumn_eq {n : ℕ} {C : BinaryCode n} (x : C) :
    parityColumn C x = (wt x.val : F) := parityWeight x.val

theorem oddIndicator_eq {n : ℕ} {C : BinaryCode n} (x : C) :
    oddIndicator (wt x.val) = if parityColumn C x = 0 then 0 else 1 := by
  rw [parityColumn_eq]
  simp only [oddIndicator, ZMod.natCast_eq_zero_iff]

theorem odd_moments_rank6 {n : ℕ} {C : BinaryCode n} (hk : rank C = 6)
    (odd : parityColumn C ≠ 0) :
    (∑ x : C, oddIndicator (wt x.val)) = 32 ∧
      (16 : ℤ) ∣ ∑ x : C, oddIndicator (wt x.val) * (wt x.val : ℤ) := by
  have cardC : Fintype.card C = 64 := by
    rw [Module.card_eq_pow_finrank (K := F)]
    change Fintype.card F ^ rank C = 64
    rw [hk, ZMod.card]
    decide
  have mass (l : C →+ F) : (∑ x : C, sign (l x)) = if l=0 then (64 : ℤ) else 0 := by
    rw [char_sum, cardC]
    rfl
  have const : ∑ _ : C, (1 : ℤ) = 64 := by simp [cardC]
  have bit₁ : ∀ a : F, 2 * (if a = 0 then (0 : ℤ) else 1) = 1 - sign a := by decide
  have bit₂ : ∀ a b : F, 4 * (if a = 0 then (0 : ℤ) else 1) * (b.val : ℤ) =
      1 - sign a - sign b + sign (a+b) := by decide
  constructor
  · have h := mass (parityColumn C)
    simp only [odd, ite_false] at h
    have hh : (2 : ℤ) * ∑ x : C, oddIndicator (wt x.val) =
        ∑ x : C, (1 - sign (parityColumn C x)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [oddIndicator_eq, bit₁]
    rw [Finset.sum_sub_distrib, const, h] at hh
    omega
  · let term (i : Fin n) : ℤ :=
      1 - (if column C i = 0 then 1 else 0) +
        (if parityColumn C + column C i = 0 then 1 else 0)
    have site (i : Fin n) :
        (∑ x : C, (4 * oddIndicator (wt x.val) * (x.val i).val : ℤ)) = 64 * term i := by
      simp_rw [oddIndicator_eq, bit₂]
      have hp := mass (parityColumn C)
      have hc := mass (column C i)
      have ha := mass (parityColumn C + column C i)
      simp only [odd, ite_false] at hp
      change (∑ x : C, sign (x.val i)) = _ at hc
      change (∑ x : C, sign (parityColumn C x + x.val i)) = _ at ha
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, const, hp, hc, ha]
      simp only [term]
      split_ifs <;> norm_num
    have eq : (4 : ℤ) * (∑ x : C, oddIndicator (wt x.val) * (wt x.val : ℤ)) =
        64 * ∑ i, term i := by
      have expand (x : C) :
          (4 : ℤ) * (oddIndicator (wt x.val) * (wt x.val : ℤ)) =
            ∑ i : Fin n, (4 * oddIndicator (wt x.val) * (x.val i).val : ℤ) := by
        conv_lhs =>
          enter [2, 2]
          rw [show wt x.val = ∑ i, (x.val i).val from norm_eq_sum x.val]
        simp only [Nat.cast_sum, ← mul_assoc, Finset.mul_sum]
      rw [Finset.mul_sum]
      simp_rw [expand]
      rw [Finset.sum_comm]
      simp_rw [site, ← Finset.mul_sum]
    refine ⟨∑ i, term i, ?_⟩
    omega

end BinaryD26
