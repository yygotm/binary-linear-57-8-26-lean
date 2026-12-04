import BinaryD26.Shortening
import BinaryD26.Projection

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

theorem bPairs_eq_dup {n : ℕ} (C : BinaryCode n) :
    bPairs C = dup C Finset.univ := by
  simp only [bPairs, dup, dupSet, Finset.card_filter, Nat.cast_sum, Finset.sum_product,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem bPairs_nonneg {n : ℕ} (C : BinaryCode n) : 0 ≤ bPairs C := by
  rw [bPairs_eq_dup]
  exact dup_nonneg _ _

theorem bPairs_pos_iff {n : ℕ} (C : BinaryCode n) :
    0 < bPairs C ↔ ∃ i j : Fin n, i ≠ j ∧ column C i = column C j := by
  rw [bPairs_eq_dup]
  unfold dup
  constructor
  · intro hp
    have hc : 0 < (dupSet C Finset.univ).card := by exact_mod_cast hp
    obtain ⟨⟨i, j⟩, h⟩ := Finset.card_pos.mp hc
    have h' := (Finset.mem_filter.mp h).2
    exact ⟨i, j, ne_of_lt h'.1, h'.2⟩
  · rintro ⟨i, j, hne, eq⟩
    have hpair (a b : Fin n) (hab : a < b) (he : column C a = column C b) :
        (a, b) ∈ dupSet C Finset.univ := by simp [dupSet, hab, he]
    have hp : (dupSet C Finset.univ).Nonempty := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨_, hpair i j h eq⟩
      · exact ⟨_, hpair j i h eq.symm⟩
    exact_mod_cast Finset.card_pos.mpr hp

theorem bPairs_le_one {n k d : ℕ} {C : BinaryCode n} (hk : rank C = k)
    (hd : HasMinDistanceAtLeast C d) (ht : n < g (k-1) d + 3)
    (hs : n < g (k-2) d + 4) : bPairs C ≤ 1 := by
  have noTriple (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
      (eij : column C i = column C j) (eil : column C i = column C l) : False := by
    have h := shorten_bound hk hd {i} {i,j,l} (by
      intro x t ht
      obtain ⟨hx, hz⟩ := mem_shorten.mp x.property
      have z := hz i (Finset.mem_singleton_self i)
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact z
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact (DFunLike.congr_fun eij (⟨x.val,hx⟩ : C)).symm.trans z
      · obtain rfl := Finset.mem_singleton.mp ht
        exact (DFunLike.congr_fun eil (⟨x.val,hx⟩ : C)).symm.trans z)
    simp [hij, hil, hjl] at h
    omega
  have noDouble (i j a b : Fin n) (hij : i ≠ j) (hab : a ≠ b)
      (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
      (eij : column C i = column C j) (eab : column C a = column C b) : False := by
    have h := shorten_bound hk hd {i,a} {i,j,a,b} (by
      intro x t ht
      obtain ⟨hx, hz⟩ := mem_shorten.mp x.property
      have zi := hz i (by simp)
      have za := hz a (by simp)
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact zi
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact (DFunLike.congr_fun eij (⟨x.val,hx⟩ : C)).symm.trans zi
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact za
      · obtain rfl := Finset.mem_singleton.mp ht
        exact (DFunLike.congr_fun eab (⟨x.val,hx⟩ : C)).symm.trans za)
    simp [hij, hab, hia, hib, hja, hjb] at h
    omega
  rw [bPairs_eq_dup]
  unfold dup
  have hcard : (dupSet C Finset.univ).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    rintro ⟨i,j⟩ hx ⟨a,b⟩ hy
    obtain ⟨hij, eij⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hab, eab⟩ := (Finset.mem_filter.mp hy).2
    by_cases hia : i = a
    · subst a
      by_cases hjb : j=b
      · subst b
        rfl
      exact (noTriple i j b (ne_of_lt hij) (ne_of_lt hab) hjb eij eab).elim
    by_cases hjb : j = b
    · subst b
      exact (noTriple j i a (ne_of_gt hij) (ne_of_gt hab) hia eij.symm eab.symm).elim
    by_cases hib : i=b
    · subst b
      exact (noTriple i j a (ne_of_lt hij) (ne_of_gt hab) (ne_of_gt (hab.trans hij)) eij eab.symm).elim
    by_cases hja : j=a
    · subst a
      exact (noTriple j i b (ne_of_gt hij) (ne_of_lt hab) (ne_of_lt (hij.trans hab)) eij.symm eab).elim
    exact (noDouble i j a b (ne_of_lt hij) (ne_of_lt hab) hia hib hja hjb eij eab).elim
  exact_mod_cast hcard

theorem bPairs_pos_of_cut {n m : ℕ} {C : BinaryCode n} (c : C) (len : wt c.val + m = n)
    (h : 0 < bPairs (cut c len).range) : 0 < bPairs C := by
  obtain ⟨i, j, hne, he⟩ := (bPairs_pos_iff _).mp h
  let ci := (outsideIndex c len).symm i
  let cj := (outsideIndex c len).symm j
  apply (bPairs_pos_iff C).mpr
  refine ⟨ci.val, cj.val, ?_, ?_⟩
  · intro h
    exact hne ((outsideIndex c len).symm.injective (Subtype.ext h))
  · ext x
    exact DFunLike.congr_fun he (⟨cut c len x, x, rfl⟩ : (cut c len).range)

end BinaryD26
