import Binary57.LateReduction
import Binary57.No120
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic Marks

 
theorem ellipticPlaneReduction (d26:Binary58.NoCode 55 7 26) :
    (∃ C:BinaryCode 57,rank C=8 ∧ HasMinDistanceAtLeast C 26) ↔
    ∃ E:BinaryCode 57,rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧ (∀ x:E,2∣wt x.val) ∧
      full E ∧ Function.Injective (column E) ∧ delta E=112 ∧ Module.finrank F (radical E)=2 ∧
      (∀ D:Chart E 6 2,PlaneRestrictions D) ∧ (∀ x:E,wt x.val≤44) ∧ 11≤Binary60.lines E Finset.univ := by
  constructor
  · intro ex
    obtain ⟨E,k,d,ev,hf,hi,br,w,b⟩:=(lateReduction d26).mp ex
    rcases br with ⟨ell,hr,p⟩|⟨ell,hr,_⟩
    · exact ⟨E,k,d,ev,hf,hi,ell,hr,p,w,b⟩
    · exact (no120 k d ev hf hi ell hr w).elim
  · rintro ⟨E,k,d,_⟩
    exact ⟨E,k,d⟩
end Binary57
