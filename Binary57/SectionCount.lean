import Binary57.AlignedSection
import Binary57.ModelSupport
namespace Binary57.Cost.Aligned
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096
variable {C : BinaryCode 57} {c : C} {i : Fin 9} (A : Aligned c i)

theorem zero_count {q : Nat} (mask : ∀ t : Fin 64,fieldBit (q.testBit t.val)=A.Q (unpack t.val))
    (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val) : delta C=64+2*countZeros q := by
  let H (x : Word 7) := sign (halfBit (A.K x).val)+sign (halfBit (A.K x+c).val)
  have sums : (∑ x,H x)=2*(delta C:ℤ)-256 := (A.pair_sum hk (fun x => sign (halfBit x.val))).symm.trans (code_sign hk ev)
  let z (u : Fin 64) : Word 6 := unpack u.val
  let E : Fin 64 ≃ Word 6 :=
    {toFun := z
     invFun := fun x => ⟨∑ j,(x j).val*2^j.val,(by decide +kernel : ∀ x : Word 6,(∑ j,(x j).val*2^j.val)<64) x⟩
     left_inv := fun x => Fin.ext ((by decide +kernel : ∀ x : Fin 64,(∑ j : Fin 6,((unpack x.val : Word 6) j).val*2^j.val)=x.val) x)
     right_inv := (by decide +kernel : ∀ x : Word 6,unpack (∑ j,(x j).val*2^j.val)=x)}
  have point (z : Word 6) : (∑ y : F,H (bitSplit.symm (z,y)))=2*sign (A.Q z) := by
    rw [Binary60.Quotient.sum_bits]; dsimp only [H]
    simp only [halfBit_add ev,A.parity,A.form,LinearEquiv.apply_symm_apply]
    have n := A.n; change hammingNorm c.val=heavyN i at n
    rcases n_values i with n1|n1 <;> rw [n1] at n ⊢ <;>
      simp only [halfBit,n] <;> generalize A.Q z=a <;> generalize A.Q 0=b <;> revert a b <;> decide
  have sg : (∑ x,H x)=2*∑ t : Fin 64,sign (fieldBit (q.testBit t.val)) := by
    rw [←bitSplit.symm.toEquiv.sum_comp H,Fintype.sum_prod_type]
    change (∑ z,∑ y : F,H (bitSplit.symm (z,y)))=_
    simp_rw [point]; rw [←Finset.mul_sum,←E.sum_comp (fun x => sign (A.Q x))]
    exact congrArg (fun v : ℤ => 2*v) (Finset.sum_congr rfl (fun x _ => congrArg sign (mask x).symm))
  have bits (t : Fin 64) : sign (fieldBit (q.testBit t.val))=2*(((if !(q.testBit t.val) then 1 else 0):Nat):ℤ)-1 := by
    cases q.testBit t.val <;> decide
  have ss := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => bits x)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum,Symplectic.list_hits (fun t => !q.testBit t)] at ss
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at ss
  change _=2*(countZeros q:ℤ)-64 at ss
  rw [sg,ss] at sums; omega
end Binary57.Cost.Aligned
