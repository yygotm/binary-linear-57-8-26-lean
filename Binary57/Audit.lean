import Binary57.StageOne
import Binary57.Control

namespace Binary57.Audit
open BinaryBasics CodeArithmetic

 

theorem lower_reduction (d26 : Binary58.NoCode 55 7 26) :
    (¬ ∃ C : Submodule (ZMod 2) (Fin 57 → ZMod 2),
      Module.finrank (ZMod 2) C = 8 ∧
      ∀ x : Fin 57 → ZMod 2, x ∈ C → x ≠ 0 → 26 ≤ hammingNorm x) ↔
    ¬ ∃ E : BinaryCode 57, Binary58.rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧
      (∀ x : E, 2 ∣ hammingNorm x.val) ∧ full E ∧ Function.Injective (column E) ∧
      Candidate (delta E) (Module.finrank F (radical E)) :=
  (stageOne d26).not

theorem target_unfolded : Statement ↔
    ¬ ∃ C : Submodule (ZMod 2) (Fin 57 → ZMod 2),
      Module.finrank (ZMod 2) C = 8 ∧
      ∀ x : Fin 57 → ZMod 2, x ∈ C → x≠0 → 26 ≤ hammingNorm x := Iff.rfl

 
theorem zero_pad_weight {n : ℕ} (x : Word n) :
    hammingNorm (Fin.cons (0:F) x : Word (n+1)) = hammingNorm x := by
  rw [norm_eq_sum,Fin.sum_univ_succ,norm_eq_sum]
  change (0:F).val + (∑ i, (x i).val) = _
  exact Nat.zero_add _

theorem pad_shorter {n : ℕ} (hn : n ≤ 57) : Statement → Binary58.NoCode n 8 26 := by
  rintro H ⟨C,hk,hd⟩
  exact H (Binary60.pad_to C hk hd hn)

 

private def sample : Form where
  q x := x 0
  B := 0
  zero := rfl
  law := by intro x a; simp [dot]

theorem sample_radical :
    sample.rad = ⊤ ∧ ∃ x ∈ sample.rad, sample.q x = 1 := by
  constructor
  · exact LinearMap.ker_zero
  · exact ⟨fun _ => 1,by change (0:M)=0; rfl,rfl⟩

set_option pp.funBinderTypes true in
set_option pp.notation false in
#print Binary57.Statement
#check @Binary57.stageOne
#check @lower_reduction
#check Binary57.Candidate
#print Binary57.Candidate
#check @Binary57.normalize
#check @Binary57.candidates
#check Binary57.Control.exists58_exact
#print axioms Binary57.stageOne
#print axioms lower_reduction
#print axioms target_unfolded
#print axioms Binary57.normalize
#print axioms Binary57.candidates
#print axioms Binary57.Form.counts
#print axioms Binary57.code_polar
#print axioms Binary57.radical_coordinates
#print axioms Binary57.no_singular_six
#print axioms Binary57.Control.exists58_exact
#print axioms Binary57.Control.not_noCode58
#print axioms zero_pad_weight
#print axioms pad_shorter
#print axioms sample_radical
end Binary57.Audit
