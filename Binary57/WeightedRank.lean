import Binary57.MarkSumCutParity
namespace Binary57
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem weighted_orthogonal_count {I X:Type} [Fintype I] [DecidableEq I] [Fintype X]
    (f:I→X→ℚ) (w:X→ℚ) (d:ℚ) (nz:d≠0)
    (pair:∀ i j:I,(∑ x:X,w x*f i x*f j x)=if i=j then d else 0) :
    Fintype.card I≤Fintype.card X := by
  let A:(I→ℚ)→ₗ[ℚ](X→ℚ):=∑ i: I,(LinearMap.proj i).smulRight (f i)
  have row (u:I→ℚ) (i:I):(∑ x:X,w x*A u x*f i x)=d*u i := by
    have ea (u:I→ℚ) (x:X):A u x=∑ j:I,u j*f j x:=by
      simp only [A,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,Finset.sum_apply,
        Pi.smul_apply,smul_eq_mul]
    simp only [ea,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    have point (j:I): (∑ x:X,w x*(u j*f j x)*f i x)=u j*(∑ x:X,w x*f j x*f i x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _=>by ring)
    simp only [point,pair,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact mul_comm _ _
  have inj:Function.Injective A:=by
    intro u v e
    funext i
    have h:=row u i
    rw [e,row v i] at h
    exact mul_left_cancel₀ nz h.symm
  have rank:=LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card] at rank

end Binary57
