import Binary57.SymplecticCode
namespace Binary57.Symplectic
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
variable {V:Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V]

 

theorem refinement_equiv (B:DualPair V) (alt:∀ x,B x x=0) (sym:∀ x y,B x y=B y x)
    (inj:Function.Injective B) (Q P:V→F) (q0:Q 0=0) (p0:P 0=0)
    (qadd:∀ x y,Q (x+y)=Q x+Q y+B x y) (padd:∀ x y,P (x+y)=P x+P y+B x y)
    (sum:(∑ x,sign (P x))=∑ x,sign (Q x)) (nz:(∑ x,sign (Q x))≠0) :
    ∃ e:V ≃ₗ[F] V,∀ x,Q (e x)=P x := by
  let l:V →ₗ[F] F := {
    toFun := fun x=>P x-Q x
    map_add' := fun x y=>by rw [padd,qadd]; abel
    map_smul' := fun t x=>by rcases Binary60.Low.bitCases t with z|z <;> subst t <;> simp [q0,p0] }
  have sur : Function.Surjective B := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (by rw [LinearMap.finrank_range_of_inj inj,Subspace.dual_finrank_eq]))
  obtain ⟨a,al⟩:=sur l
  have diff (x:V) : B a x=P x-Q x := DFunLike.congr_fun al x
  have trans (x:V) : sign (Q (x+a))=sign (P x)*sign (Q a) := by
    rw [qadd,sym x a,diff,←sign_add]; congr 1; abel
  have shift:=Equiv.sum_comp (Equiv.addRight a) (fun x:V=>sign (Q x))
  change (∑ x,sign (Q (x+a)))=∑ x,sign (Q x) at shift
  simp only [trans,←Finset.sum_mul,sum] at shift
  have singular:Q a=0 := by by_contra h; rw [show sign (Q a)= -1 from by simp [sign,h]] at shift; omega
  let t : V →ₗ[F] V := LinearMap.id+(B a).smulRight a
  have formula x : t x=x+(B a x) • a:=rfl
  have unit (x:V) : t (t x)=x := by
    have fixed : B a (t x)=B a x := by rw [formula,map_add,map_smul,alt,smul_zero,add_zero]
    rw [formula (t x),fixed,formula]
    rw [add_assoc,←add_smul,CharTwo.add_self_eq_zero,zero_smul,add_zero]
  let e:=LinearEquiv.ofBijective t ⟨Function.LeftInverse.injective unit,Function.RightInverse.surjective unit⟩
  refine ⟨e,fun x=>?_⟩
  change Q (t x)=_; rw [formula]; have d:=diff x
  rcases Binary60.Low.bitCases (B a x) with b|b
  · rw [b,zero_smul,add_zero]; rw [b] at d; exact (sub_eq_zero.mp d.symm).symm
  · rw [b,one_smul,qadd,singular,add_zero,sym x a,diff]; abel
end Binary57.Symplectic
