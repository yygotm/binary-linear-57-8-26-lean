import Binary57.FortyFour
import Binary57.FrameReduction
import Binary57.SinglePeak
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

 
def EllipticPairs (C : BinaryCode 57) : Prop :=
  ∃ D : Chart C 4 4,∃ A : FiveFrame D,(D.group 0).card=0 ∧
    ∃ v : Fin 5 → Word 4,∃ d : Word 4,d≠0 ∧
    (∀ i u,D.fibreH (A.pt i).val u=atom (v i) u+atom (v i+d) u) ∧
    ∀ z,degreeLE 1 (fun u => heightParity (A.liftAt v z u).val-
      ((atom (0:Word 4) u+atom d u : ℤ):F))

theorem elliptic_pairs {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C)) (δ : delta C=96) :
    EllipticPairs C := by
  obtain ⟨D,A,m,v,d,rep,affine⟩ := elliptic_full_only hk hd ev hf hi δ
  refine ⟨D,A,m,v,d,?_,rep,affine⟩
  rintro rfl
  exact A.single_peak_impossible hk hd ev δ m v (by simpa only [add_zero] using rep)

theorem stageThreeBounds (d26 : Binary58.NoCode 55 7 26) :
    (∃ C : BinaryCode 57,rank C=8 ∧ HasMinDistanceAtLeast C 26) ↔
    ∃ E : BinaryCode 57,rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧ (∀ x : E,2∣wt x.val) ∧
      full E ∧ Function.Injective (column E) ∧ AfterBalanced (delta E) (Module.finrank F (radical E)) ∧
      (∀ x : E,wt x.val≤44) ∧ 11≤Binary60.lines E Finset.univ ∧ (delta E=96 → EllipticPairs E) := by
  constructor
  · intro ex
    obtain ⟨E,k,d,ev,hf,hi,branches,_,lines⟩ := (afterBalanced d26).mp ex
    exact ⟨E,k,d,ev,hf,hi,branches,weight_le_fortyfour k d ev hf hi branches,lines,elliptic_pairs k d ev hf hi⟩
  · rintro ⟨E,k,d,_⟩; exact ⟨E,k,d⟩
end Binary57
