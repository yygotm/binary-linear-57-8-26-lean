import Binary57.ExcessEvaluation
namespace Binary57.TenComplement
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000

def dualMap (S:Word 6→ₗ[F] Word 6) : Word 6→ₗ[F] Word 6:=
  LinearMap.pi (fun i=>Binary60.dotLin (S (unit 6 i)))

theorem dual_rule (S:Word 6→ₗ[F] Word 6) (p x:Word 6):
    dot (dualMap S p) x=dot p (S x) := by
  have t:=congrArg (Binary60.dotLin p) (map_sum S (fun i:Fin 6=>x i • unit 6 i) Finset.univ)
  rw [Isotropic.decompose] at t
  simp only [map_sum,map_smul,smul_eq_mul] at t
  change dot (S x) p=∑ i,x i*dot (S (unit 6 i)) p at t
  rw [dot_comm p (S x),t]
  apply Finset.sum_congr rfl
  intro i _
  change dot p (S (unit 6 i))*x i=x i*dot (S (unit 6 i)) p
  rw [dot_comm p]
  exact mul_comm _ _

noncomputable def dualEquiv (S:Word 6≃ₗ[F] Word 6) : Word 6≃ₗ[F] Word 6 := by
  have I:Function.Injective (dualMap S.toLinearMap):=by
    intro p q e
    funext i
    obtain ⟨x,h⟩:=S.surjective (unit 6 i)
    have t:=congrArg (fun z:Word 6=>dot z x) e
    rw [dual_rule,dual_rule] at t
    change dot p (S x)=dot q (S x) at t
    rw [h] at t
    simpa [dot,unit,Pi.single_apply] using t
  exact LinearEquiv.ofBijective _ ⟨I,Finite.surjective_of_injective I⟩

variable {C:BinaryCode 57} (D:Chart C 6 2)

noncomputable def transport (hr:Module.finrank F (radical C)=2) (S:Word 6≃ₗ[F] Word 6) :
    Word 6≃ₗ[F] Word 6 := (D.phaseVectorEquiv hr).trans (dualEquiv S)

theorem transport_apply (hr:Module.finrank F (radical C)=2) (S:Word 6≃ₗ[F] Word 6) (p x:Word 6) :
    dot (transport D hr S p) x=D.quotientPair p (S x) := by
  change dot (dualMap S.toLinearMap (D.phaseVector p)) x=_
  rw [dual_rule,dot_comm,D.phaseVector_rule]
  rfl

theorem recover_dual (hr:Module.finrank F (radical C)=2) (g Q:Word 6→F)
    (four:∀ x,D.FT (fun y=>sign (g y)) x=(-8)*sign (Q x))
    (p:Word 6):D.FT (fun x=>sign (Q x)) p=(-8)*sign (g p) := by
  have t:=D.plane_twice hr (fun y=>sign (g y)) p
  have q:D.FT (D.FT (fun y=>sign (g y))) p=
      (-8)*D.FT (fun x=>sign (Q x)) p:=by
    change (∑ x,D.FT (fun y=>sign (g y)) x*D.pk p x)=(-8)*(∑ x,sign (Q x)*D.pk p x)
    simp only [four,mul_assoc,←Finset.mul_sum]
  rw [q] at t
  omega

end Binary57.TenComplement
