import Binary57.RestrictedScalarWalsh
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
variable {C:BinaryCode 57} (D:Chart C 6 2)

 
theorem full_signal (hi:Function.Injective (column C)) (l:Word 2→+F) (z:Word 6→+F) :
    0≤∑ x:Word 6,D.signedGroup l x*sign (z x) ∧
    (∑ x:Word 6,D.signedGroup l x*sign (z x))≤64 := by
  let S := (D.group l).filter (fun i=>D.phase i=z)
  have eq : (∑ x:Word 6,D.signedGroup l x*sign (z x))=64*(S.card:ℤ) := by
    simp only [signedGroup,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [char_pair,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,S,
      show (Fintype.card (Word 6):ℤ)=64 by decide]
    ring
  have cap:S.card≤1:=by
    apply Finset.card_le_one.mpr
    intro i mi j mj
    obtain ⟨fi,zi⟩:=Finset.mem_filter.mp mi
    obtain ⟨fj,zj⟩:=Finset.mem_filter.mp mj
    exact D.phase_inj hi l fi fj (zi.trans zj.symm)
  rw [eq]; omega
end Binary57.Chart
