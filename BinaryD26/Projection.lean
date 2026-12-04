import BinaryD26.Basic

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

noncomputable def outsideIndex {n m : ℕ} {C : BinaryCode n} (c : C)
    (len : wt c.val + m = n) : (outside c.val) ≃ Fin m :=
  Fintype.equivFinOfCardEq (by
    have off := outside_card c.val
    rw [Fintype.card_coe]
    change _ + wt c.val = n at off
    omega)

noncomputable def cut {n m : ℕ} {C : BinaryCode n} (c : C)
    (len : wt c.val + m = n) : C →ₗ[F] Word m where
  toFun x i := x.val ((outsideIndex c len).symm i).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cut_weight {n m : ℕ} {C : BinaryCode n} (c : C)
    (len : wt c.val + m = n) (x : C) :
    wt (cut c len x) = wt (puncture c.val C x) := by
  simp only [wt, norm_eq_sum]
  change (∑ i : Fin m, (x.val ((outsideIndex c len).symm i).val).val) = _
  rw [Equiv.sum_comp (outsideIndex c len).symm (fun i => (x.val i.val).val)]
  rw [Finset.sum_coe_sort (outside c.val) (fun i : Fin n => (x.val i).val)]
  change (∑ i ∈ outside c.val, (x.val i).val) =
    ∑ i : Fin n, (if c.val i = 0 then x.val i else 0).val
  simp only [outside, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> simp)

theorem cut_rank {n m d k : ℕ} {C : BinaryCode n} (hk : rank C = k+1)
    (hd : HasMinDistanceAtLeast C d) (c : C) (hn : c ≠ 0)
    (small : wt c.val < 2*d) (len : wt c.val + m = n) :
    rank (cut c len).range = k := by
  have eq : (cut c len).ker = (puncture c.val C).ker := by
    ext x
    simp only [LinearMap.mem_ker, ← hammingNorm_eq_zero, cut_weight, wt]
  have h1 := (cut c len).finrank_range_add_finrank_ker
  have h2 := (puncture c.val C).finrank_range_add_finrank_ker
  have hr := residual_dimension hd c hn small
  rw [eq] at h1
  unfold rank at *
  omega

theorem cut_dist {n m d : ℕ} {C : BinaryCode n} (hd : HasMinDistanceAtLeast C d)
    (c : C) (len : wt c.val + m = n) :
    HasMinDistanceAtLeast (cut c len).range (d - wt c.val / 2) := by
  rintro y ⟨x, rfl⟩ hy
  have hn : puncture c.val C x ≠ 0 := by
    intro hz
    apply hy
    apply hammingNorm_eq_zero.mp
    rw [show hammingNorm (cut c len x) = _ from cut_weight c len x, hz]
    exact hammingNorm_zero
  rw [show hammingNorm (cut c len x) = _ from cut_weight c len x]
  exact residual_distance hd c _ ⟨x, rfl⟩ hn

theorem cut_pair {n m : ℕ} {C : BinaryCode n} (c : C)
    (len : wt c.val + m = n) (x : C) :
    wt x.val + wt (x.val+c.val) = wt c.val + 2*wt (cut c len x) := by
  rw [cut_weight]
  exact projected_pair c x

theorem wt_add_ones {n : ℕ} (x : Word n) : wt (x+1) + wt x = n := by
  simp only [wt, norm_eq_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.one_apply]
  have bits : ∀ a : F, (a+1).val + a.val = 1 := by decide
  simp_rw [bits]
  simp

theorem full_weight_eq_ones {n : ℕ} {x : Word n} (hw : wt x = n) : x = 1 := by
  have hsub : (Finset.univ.filter fun i : Fin n => x i ≠ 0) ⊆ Finset.univ :=
    Finset.filter_subset _ _
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq hw.symm)
  funext i
  have hi : i ∈ (Finset.univ.filter fun j : Fin n => x j ≠ 0) :=
    heq.symm ▸ Finset.mem_univ i
  exact (by decide : ∀ a : F, a ≠ 0 → a = 1) _ (Finset.mem_filter.mp hi).2

end BinaryD26
