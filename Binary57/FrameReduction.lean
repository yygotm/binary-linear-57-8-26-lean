import Binary57.FrameShort
import Binary57.FrameAffine
import Binary57.TwoAtoms
import Binary57.HeavyWord
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

 


theorem elliptic_full_only {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C)) (ell : delta C=96) :
    ∃ D : Chart C 4 4,∃ A : FiveFrame D,(D.group 0).card=0 ∧
      ∃ v : Fin 5 → Word 4,∃ d : Word 4,
        (∀ i u,D.fibreH (A.pt i).val u=atom (v i) u+atom (v i+d) u) ∧
        ∀ z,degreeLE 1 (fun u => heightParity (A.liftAt v z u).val-
          ((atom (0:Word 4) u+atom d u : ℤ):F)) := by
  have cand := candidates hk hd ev
  have dim : Module.finrank F (radical C)=4 := by unfold Candidate at cand; omega
  obtain ⟨D⟩ := exists_chart (q:=4) hk dim (by decide)
  obtain ⟨A⟩ := fiveFrame D hk ev ell dim
  have m : (D.group 0).card=0 := by
    rcases A.constant_cases hk hd ev hf ell with z|one|three
    · exact z
    · exact (A.nonempty_shortening hk hd ev hf hi ell (b:=0) one (by decide)).elim
    · exact (A.nonempty_shortening hk hd ev hf hi ell (b:=1) three (by decide)).elim
  obtain ⟨d,rep⟩ := D.common_difference hk hd ev ell (weight_le_fortyeight hk hd hf hi ev) m
  choose v t diff eq using (fun i => rep (A.pt i))
  have pair (i) : t i=v i+d := by
    rw [←diff i]; ext j; exact (by decide : ∀ a b : F,b=a+(a+b)) _ _
  have e (i u) := eq i u
  simp_rw [pair] at e
  refine ⟨D,A,m,v,d,e,A.affine_slices ev v _ ?_⟩
  intro i u; rw [A.lift_point]
  change ((D.fibreH _ (v i+u):ℤ):F)=_
  rw [e]
  have flip (a b c : Word 4) : a+b=a+c ↔ b=c := add_left_cancel_iff
  have zero : v i+u=v i ↔ u=0 := by simp
  simp only [atom,flip,zero]
end Binary57
