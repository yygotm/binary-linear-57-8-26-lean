import BinaryD26.SmallCodes

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

noncomputable def parityCheck {n k : ℕ} (C : BinaryCode n)
    (h : Module.finrank F (Word n ⧸ C) = k) : Word n →ₗ[F] Word k :=
  ((FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (show Module.finrank F (Word n ⧸ C) = Module.finrank F (Word k) by
      rw [h, Module.finrank_fin_fun])).some.toLinearMap).comp C.mkQ

theorem parityCheck_ker {n k : ℕ} (C : BinaryCode n)
    (h : Module.finrank F (Word n ⧸ C) = k) : (parityCheck C h).ker = C := by
  unfold parityCheck
  simp [LinearMap.ker_comp]

theorem single_weight {n : ℕ} (i : Fin n) : wt (Pi.single i (1 : F)) = 1 := by
  have he : (Finset.univ.filter (fun j : Fin n => (Pi.single i (1:F) : Word n) j ≠ 0)) = {i} := by
    ext j
    by_cases hj : i = j
    · subst j
      simp
    · have hji : j ≠ i := Ne.symm hj
      simp [hji]
  change (Finset.univ.filter (fun j : Fin n => (Pi.single i (1:F) : Word n) j ≠ 0)).card = 1
  rw [he, Finset.card_singleton]

theorem check_nonzero {n k : ℕ} {C : BinaryCode n}
    (h : Module.finrank F (Word n ⧸ C) = k) (dist : HasMinDistanceAtLeast C 2) (i : Fin n) :
    parityCheck C h (Pi.single i 1) ≠ 0 := by
  intro hz
  have hm : Pi.single i 1 ∈ C := parityCheck_ker C h ▸ (show _ ∈ (parityCheck C h).ker from hz)
  have hwt := single_weight i
  have hn : (Pi.single i (1:F) : Word n) ≠ 0 :=
    fun h => by simp [wt, h] at hwt
  have hlow := dist _ hm hn
  change 2 ≤ wt (Pi.single i (1:F)) at hlow
  omega

theorem word_eq_sum_single {n : ℕ} (x : Word n) :
    (∑ i : Fin n, x i • Pi.single i (1 : F)) = x := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

 
theorem even_codim_one {n : ℕ} {C : BinaryCode n} (hk : rank C + 1 = n)
    (hd : HasMinDistanceAtLeast C 2) (x : C) : 2 ∣ wt x.val := by
  have dim := Submodule.finrank_quotient_add_finrank C
  rw [Module.finrank_fin_fun] at dim
  change Module.finrank F (Word n ⧸ C) + rank C = n at dim
  have dq : Module.finrank F (Word n ⧸ C) = 1 := by omega
  let p := parityCheck C dq
  have bits : ∀ a : Word 1, a ≠ 0 → a 0 = 1 := by decide
  have columns (i : Fin n) : p (Pi.single i 1) 0 = 1 := bits _ (check_nonzero dq hd i)
  have he : p x.val = 0 := by
    have hm : x.val ∈ p.ker := by
      rw [show p.ker = C from parityCheck_ker C dq]
      exact x.property
    exact hm
  have eq : p x.val 0 = ∑ i, x.val i := by
    conv_lhs => rw [← word_eq_sum_single x.val, map_sum]
    simp [Finset.sum_apply, columns]
  rw [he, Pi.zero_apply, parityWeight] at eq
  exact (ZMod.natCast_eq_zero_iff _ _).mp eq.symm

end BinaryD26
