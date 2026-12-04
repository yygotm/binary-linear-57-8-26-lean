import BinaryD26.Initial
import BinaryD26.ParityCheck
import BinaryD26.Projection

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

theorem check_injective {n k : ℕ} {C : BinaryCode n}
    (h : Module.finrank F (Word n ⧸ C) = k) (dist : HasMinDistanceAtLeast C 3) :
    Function.Injective (fun i : Fin n => parityCheck C h (Pi.single i 1)) := by
  intro i j e
  change parityCheck C h (Pi.single i 1) = parityCheck C h (Pi.single j 1) at e
  by_contra hne
  let x : Word n := Pi.single i 1 + Pi.single j 1
  have zero : parityCheck C h x = 0 := by
    change parityCheck C h (Pi.single i 1 + Pi.single j 1) = 0
    rw [map_add,e]
    funext p
    exact CharTwo.add_self_eq_zero _
  have hmem : x ∈ C := parityCheck_ker C h ▸ (show x ∈ (parityCheck C h).ker from zero)
  have w2 : wt x = 2 := by
    have eq : (Finset.univ.filter (fun t => x t ≠ 0)) = {i,j} := by
      ext t
      by_cases a : i=t <;> by_cases b : j=t <;>
        simp_all only [x, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
          Pi.single_apply, Finset.mem_insert, Finset.mem_singleton, ite_true, ite_false] <;>
        simp_all [eq_comm]
    change (Finset.univ.filter (fun t => x t ≠ 0)).card = 2
    rw [eq]
    simp [hne]
  have hn : x ≠ 0 := fun hx => by simp [hx, wt] at w2
  have lo := dist x hmem hn
  change 3 ≤ wt x at lo
  omega

 
theorem hamming7_ones {H : BinaryCode 7} (hk : rank H = 4)
    (hd : HasMinDistanceAtLeast H 3) : (1 : Word 7) ∈ H := by
  have dim := Submodule.finrank_quotient_add_finrank H
  rw [Module.finrank_fin_fun] at dim
  change Module.finrank F (Word 7 ⧸ H) + rank H = 7 at dim
  have dq : Module.finrank F (Word 7 ⧸ H) = 3 := by omega
  let p := parityCheck H dq
  let col (i : Fin 7) := p (Pi.single i 1)
  have inj : Function.Injective col := check_injective dq hd
  have nz (i : Fin 7) : col i ≠ 0 := check_nonzero dq (fun x hx hn => (by decide : 2 ≤ 3).trans (hd x hx hn)) i
  have hc : Fintype.card (Word 3) = 8 := by simp [Word, ZMod.card]
  have cover : Finset.univ.image col = (Finset.univ : Finset (Word 3)).erase 0 := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_erase.mpr ⟨nz i, Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc,
        Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  have zsum : ∑ u ∈ (Finset.univ : Finset (Word 3)).erase 0, u = 0 := by decide
  have hzero : p 1 = 0 := by
    calc
      p 1 = ∑ i : Fin 7, col i := by
        conv_lhs => rw [← word_eq_sum_single (1 : Word 7), map_sum]
        simp [col]
      _ = ∑ u ∈ Finset.univ.image col, u := by
        rw [Finset.sum_image]
        exact fun _ _ _ _ h => inj h
      _ = _ := cover ▸ zsum
  exact parityCheck_ker H dq ▸ (show (1 : Word 7) ∈ p.ker from hzero)

theorem weight_ones (n : ℕ) : wt (1 : Word n) = n := by
  simp [wt, hammingNorm]

theorem hamming7_weights {H : BinaryCode 7} (hd : HasMinDistanceAtLeast H 3)
    (j : H) (hj : j.val = 1) (x : H) :
    wt x.val ∈ ({0,3,4,7} : Finset ℕ) := by
  by_cases hx : x = 0
  · simp [hx, wt]
  by_cases hxj : x = j
  · simp [hxj, hj, weight_ones]
  have hmin := hd _ x.property (fun e => hx (Subtype.ext e))
  have hmin' := hd _ (H.add_mem x.property j.property) (add_ne_zero_of_ne hxj)
  rw [hj] at hmin'
  change 3 ≤ wt (x.val+1) at hmin'
  change 3 ≤ wt x.val at hmin
  have hs := wt_add_ones x.val
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end BinaryD26
