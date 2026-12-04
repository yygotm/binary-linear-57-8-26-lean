import BinaryD26.Initial

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

 
def commonZeroWeight {n : ℕ} (a b c x : Word n) : ℕ :=
  ∑ i : Fin n, if a i = 0 ∧ b i = 0 ∧ c i = 0 then (x i).val else 0

private def oneBlockWeight {n : ℕ} (a b c x : Word n) : ℕ :=
  ∑ i : Fin n, if a i ≠ 0 ∧ b i = 0 ∧ c i = 0 then (x i).val else 0

private def oneBlockSize {n : ℕ} (a b c : Word n) : ℕ :=
  ∑ i : Fin n, if a i ≠ 0 ∧ b i = 0 ∧ c i = 0 then 1 else 0

private def wZ {n : ℕ} (x : Word n) : ℤ := wt x

private def sumShifts {n : ℕ} (a b c x : Word n) : ℤ :=
  (wZ (x+a) + wZ x) + (wZ (x+b+a) + wZ (x+b)) +
    (wZ (x+c+a) + wZ (x+c)) + (wZ (x+b+c+a) + wZ (x+b+c))

private def diffShifts {n : ℕ} (a b c x : Word n) : ℤ :=
  (wZ (x+a) - wZ x) + (wZ (x+b+a) - wZ (x+b)) +
    (wZ (x+c+a) - wZ (x+c)) + (wZ (x+b+c+a) - wZ (x+b+c))

private theorem sum_shift_difference {n : ℕ} (a b c x : Word n) :
    sumShifts a b c x - sumShifts a b c 0 = 8 * (commonZeroWeight a b c x : ℤ) := by
  let v (u : F) : ℤ := u.val
  let f (a b c x : F) : ℤ := (v (x+a) + v x) + (v (x+b+a) + v (x+b)) +
    (v (x+c+a) + v (x+c)) + (v (x+b+c+a) + v (x+b+c))
  have bit : ∀ a b c x : F, f a b c x - f a b c 0 =
      8*(if a=0 ∧ b=0 ∧ c=0 then v x else 0) := by decide
  simp only [sumShifts, wZ, commonZeroWeight, wt, norm_eq_sum, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_zero, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Pi.add_apply, Pi.zero_apply]
  exact Finset.sum_congr rfl (fun i _ => bit (a i) (b i) (c i) (x i))

private theorem diff_shifts_block {n : ℕ} (a b c x : Word n) :
    diffShifts a b c x = 4 * ((oneBlockSize a b c : ℤ) - 2 * (oneBlockWeight a b c x : ℤ)) := by
  let v (u : F) : ℤ := u.val
  let f (a b c x : F) : ℤ := (v (x+a) - v x) + (v (x+b+a) - v (x+b)) +
    (v (x+c+a) - v (x+c)) + (v (x+b+c+a) - v (x+b+c))
  have bit : ∀ a b c x : F, f a b c x =
      4*((if a≠0 ∧ b=0 ∧ c=0 then 1 else 0) -
        2*(if a≠0 ∧ b=0 ∧ c=0 then v x else 0)) := by decide
  simp only [diffShifts, wZ, oneBlockSize, oneBlockWeight, wt, norm_eq_sum, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl (fun i _ => bit (a i) (b i) (c i) (x i))

 
theorem no_two_on_common_zeros {C : BinaryCode 55} (hd : HasMinDistanceAtLeast C 26)
    (a b c : C) (ha : wt a.val = 36)
    (hb : wt b.val = 26) (hba : wt (b+a).val = 26)
    (hc : wt c.val = 26) (hca : wt (c+a).val = 26)
    (hbc : wt (b+c).val = 26) (hbca : wt (b+c+a).val = 26)
    (x : C) : commonZeroWeight a.val b.val c.val x.val ≠ 2 := by
  intro hx
  have lower (y : C) (e : ∀ i : Fin 55,
      a.val i = 0 → b.val i = 0 → c.val i = 0 → y.val i = x.val i) :
      (26 : ℤ) ≤ wZ y.val := by
    have hsame : commonZeroWeight a.val b.val c.val y.val =
        commonZeroWeight a.val b.val c.val x.val := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with h
      · rw [e i h.1 h.2.1 h.2.2]
      · rfl
    have hn : y.val ≠ 0 := by
      intro zero
      rw [zero, hx] at hsame
      simp [commonZeroWeight] at hsame
    change (26 : ℤ) ≤ (hammingNorm y.val : ℤ)
    exact_mod_cast hd _ y.property hn
  have lo0 := lower x (fun _ _ _ _ => rfl)
  have loa := lower (x+a) (by intro i ia ib ic; simp [Submodule.coe_add, ia])
  have lob := lower (x+b) (by intro i ia ib ic; simp [Submodule.coe_add, ib])
  have loba := lower (x+b+a) (by intro i ia ib ic; simp [Submodule.coe_add, ia, ib])
  have loc := lower (x+c) (by intro i ia ib ic; simp [Submodule.coe_add, ic])
  have loca := lower (x+c+a) (by intro i ia ib ic; simp [Submodule.coe_add, ia, ic])
  have lobc := lower (x+b+c) (by intro i ia ib ic; simp [Submodule.coe_add, ib, ic])
  have lobca := lower (x+b+c+a) (by intro i ia ib ic; simp [Submodule.coe_add, ia, ib, ic])
  have zeroSum : sumShifts a.val b.val c.val 0 = 192 := by
    simp only [sumShifts, zero_add, wZ]
    change ((wt a.val : ℤ) + (wt (0 : Word 55) : ℤ)) +
       ((wt (b+a).val : ℤ) + wt b.val) + ((wt (c+a).val : ℤ) + wt c.val) +
       ((wt (b+c+a).val : ℤ) + wt (b+c).val) = 192
    rw [ha,hba,hb,hca,hc,hbca,hbc,show wt (0 : Word 55)=0 from hammingNorm_zero]
    norm_num
  have zeroDiff : diffShifts a.val b.val c.val 0 = 36 := by
    simp only [diffShifts, zero_add, wZ]
    change ((wt a.val : ℤ) - (wt (0 : Word 55) : ℤ)) +
       ((wt (b+a).val : ℤ) - wt b.val) + ((wt (c+a).val : ℤ) - wt c.val) +
       ((wt (b+c+a).val : ℤ) - wt (b+c).val) = 36
    rw [ha,hba,hb,hca,hc,hbca,hbc,show wt (0 : Word 55)=0 from hammingNorm_zero]
    norm_num
  have hs := sum_shift_difference a.val b.val c.val x.val
  rw [zeroSum, hx] at hs
  have hsum : wZ (x+a).val + wZ x.val + (wZ (x+b+a).val + wZ (x+b).val) +
      (wZ (x+c+a).val + wZ (x+c).val) + (wZ (x+b+c+a).val + wZ (x+b+c).val) = 208 := by
    change sumShifts a.val b.val c.val x.val = 208
    omega
  have hd0 := diff_shifts_block a.val b.val c.val 0
  rw [zeroDiff] at hd0
  have hzero : oneBlockWeight a.val b.val c.val 0 = 0 := by simp [oneBlockWeight]
  rw [hzero] at hd0
  have hd1 : diffShifts a.val b.val c.val x.val = 0 := by
    change wZ (x+a).val - wZ x.val + (wZ (x+b+a).val - wZ (x+b).val) +
      (wZ (x+c+a).val - wZ (x+c).val) + (wZ (x+b+c+a).val - wZ (x+b+c).val) = 0
    omega
  rw [diff_shifts_block] at hd1
  omega

end BinaryD26
