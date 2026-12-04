import BinaryD26.Projection

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

theorem cut_ker {n m d : ℕ} {C : BinaryCode n} (hd : HasMinDistanceAtLeast C d)
    (c : C) (small : wt c.val < 2*d) (len : wt c.val + m = n) :
    (cut c len).ker = Submodule.span F {c} := by
  rw [← residual_ker hd c small]
  ext x
  simp only [LinearMap.mem_ker, ← hammingNorm_eq_zero, cut_weight, wt]

 
theorem sum_cut {n m d : ℕ} {C : BinaryCode n} (hd : HasMinDistanceAtLeast C d)
    (c : C) (hn : c ≠ 0) (small : wt c.val < 2*d) (len : wt c.val + m = n)
    (f : Word m → ℤ) :
    (∑ x : C, f (cut c len x)) = 2 * ∑ y : (cut c len).range, f y.val := by
  let p := (cut c len).rangeRestrict
  have onto : Function.Surjective p := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have sec (y : (cut c len).range) : p (s y) = y :=
    DFunLike.congr_fun hs y
  have ker : p.ker = Submodule.span F {c} := by
    rw [← cut_ker hd c small len]
    ext x
    exact ⟨fun hx => congrArg Subtype.val hx, fun hx => Subtype.ext hx⟩
  have zero : p c = 0 := by
    have h : c ∈ p.ker := ker ▸ Submodule.mem_span_singleton_self c
    exact h
  let L (ya : (cut c len).range × F) : C := s ya.1 + ya.2 • c
  have mapL (ya : (cut c len).range × F) : p (L ya) = ya.1 := by
    simp [L, sec, zero]
  have inj : Function.Injective L := by
    rintro ⟨y, a⟩ ⟨z, b⟩ he
    have h : y = z := (mapL (y,a)).symm.trans ((congrArg p he).trans (mapL (z,b)))
    subst z
    change s y + a • c = s y + b • c at he
    have e := add_left_cancel he
    refine Prod.ext rfl ?_
    rcases (by decide : ∀ u : F, u = 0 ∨ u = 1) a with rfl | rfl <;>
      rcases (by decide : ∀ u : F, u = 0 ∨ u = 1) b with rfl | rfl <;> simp_all
  have surj : Function.Surjective L := by
    intro x
    have hx : x - s (p x) ∈ p.ker := by
      change p (x - s (p x)) = 0
      rw [map_sub, sec, sub_self]
    rw [ker, Submodule.mem_span_singleton] at hx
    obtain ⟨a, ha⟩ := hx
    refine ⟨(p x, a), ?_⟩
    change s (p x) + a • c = x
    rw [ha]
    abel
  let e := Equiv.ofBijective L ⟨inj, surj⟩
  calc
    _ = ∑ ya : (cut c len).range × F, f (cut c len (L ya)) :=
      (Equiv.sum_comp e (fun x => f (cut c len x))).symm
    _ = ∑ ya : (cut c len).range × F, f ya.1.val := by
      apply Finset.sum_congr rfl
      intro ya _
      exact congrArg (fun y : (cut c len).range => f y.val) (mapL ya)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp [F, ZMod.card, mul_comm]

def inside {n : ℕ} (c : Word n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => c i ≠ 0)

theorem signed_inside {n : ℕ} (c x : Word n) :
    signed (inside c) x = (wt (x+c) : ℤ) - wt x := by
  have bits : ∀ a b : F,
      (if b ≠ 0 then sign a else 0) = ((a+b).val : ℤ) - a.val := by decide
  simp [signed, inside, Finset.sum_filter, bits, wt, norm_eq_sum, Finset.sum_sub_distrib]

theorem signed_inside_lower {n : ℕ} {C : BinaryCode n} (c : C) :
    (2 : ℤ)^(rank C) * (wt c.val : ℤ) ≤ ∑ x : C, (signed (inside c.val) x.val)^2 := by
  rw [signed_second]
  have count : (inside c.val).card = wt c.val := rfl
  rw [count]
  have h := dup_nonneg C (inside c.val)
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)

 
theorem cut_pair_budget {n m d : ℕ} {C : BinaryCode n} (hd : HasMinDistanceAtLeast C d)
    (c : C) (hn : c ≠ 0) (small : wt c.val < 2*d) (len : wt c.val + m = n)
    (price : Word n → ℤ) (limit : Word m → ℤ)
    (h : ∀ x : C, price x.val + price (x+c).val ≤ limit (cut c len x)) :
    (∑ x : C, price x.val) ≤ ∑ y : (cut c len).range, limit y.val := by
  have sum := Finset.sum_le_sum (fun (x : C) (_ : x ∈ Finset.univ) => h x)
  change (∑ x : C, (price x.val + price (x+c).val)) ≤ ∑ x : C, limit (cut c len x) at sum
  have translate : (∑ x : C, price (x+c).val) = ∑ x : C, price x.val :=
    Equiv.sum_comp (Equiv.addRight c) (fun x : C => price x.val)
  rw [Finset.sum_add_distrib, translate, sum_cut hd c hn small len limit] at sum
  omega

end BinaryD26
