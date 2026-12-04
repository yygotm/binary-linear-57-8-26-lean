import BinaryD26.Initial

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open Binary60.Distance14 (compressed)
open scoped BigOperators Classical

 
theorem shorten_equal_columns {n m k d : ℕ} {C : BinaryCode n} (hk : rank C = k+1)
    (hd : HasMinDistanceAtLeast C d) (hf : full C) {i j : Fin n}
    (hne : i ≠ j) (he : column C i = column C j) (hlen : m+2 = n) :
    ∃ E : BinaryCode m, rank E = k ∧ HasMinDistanceAtLeast E d := by
  let f := lincol C i
  let K := f.ker.map C.subtype
  have hfn : f ≠ 0 := by
    intro h
    apply hf i
    ext x
    exact DFunLike.congr_fun h x
  have hr : rank K = Module.finrank F f.ker :=
    (Submodule.equivMapOfInjective C.subtype C.subtype_injective f.ker).finrank_eq.symm
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hfn
  change _ + 1 = rank C at hker
  have hd' : HasMinDistanceAtLeast K d := by
    rintro _ ⟨x, hx, rfl⟩
    exact hd _ x.property
  have noCols := effective_away (C := K) {i,j} (by
    rintro ⟨_, x, hx, rfl⟩ z hz
    have hi : x.val i = 0 := hx
    rcases Finset.mem_insert.mp hz with rfl | hj
    · exact hi
    · obtain rfl := Finset.mem_singleton.mp hj
      exact (DFunLike.congr_fun he x).symm.trans hi)
  simp [hne] at noCols
  exact compressed (show rank K = k by omega) hd' (by omega)

theorem full_of_shorter_noCode {n k d : ℕ} {C : BinaryCode (n+1)}
    (hk : rank C = k) (hd : HasMinDistanceAtLeast C d) (hn : NoCode n k d) : full C := by
  apply full_of_effective
  by_contra h
  have hb := effective_le C
  exact hn (compressed hk hd (by omega))

theorem count_le_one_of_close {n d w : ℕ} {R : BinaryCode n}
    (hd : HasMinDistanceAtLeast R d) (h : 2*n < d+2*w) :
    wordCount R w ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hne
  have hxw : wt x.val = w := (Finset.mem_filter.mp hx).2
  have hyw : wt y.val = w := (Finset.mem_filter.mp hy).2
  have hh := weight_triangle_bound x.val y.val
  have hlo := hd _ (R.add_mem x.property y.property) (add_ne_zero_of_ne hne)
  change d ≤ wt (x.val+y.val) at hlo
  omega

theorem no_two_close_weights {n d v w : ℕ} {R : BinaryCode n}
    (hd : HasMinDistanceAtLeast R d) (h : 2*n < d+v+w) (hwv : v ≠ w) :
    wordCount R v = 0 ∨ wordCount R w = 0 := by
  by_contra! hboth
  obtain ⟨x, hx⟩ := count_pos.mp (Nat.pos_of_ne_zero hboth.1)
  obtain ⟨y, hy⟩ := count_pos.mp (Nat.pos_of_ne_zero hboth.2)
  change wt x.val = v at hx
  change wt y.val = w at hy
  have hne : x ≠ y := by intro he; rw [he, hy] at hx; exact hwv hx.symm
  have hh := weight_triangle_bound x.val y.val
  have hlo := hd _ (R.add_mem x.property y.property) (add_ne_zero_of_ne hne)
  change d ≤ wt (x.val+y.val) at hlo
  omega

end BinaryD26
