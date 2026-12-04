import Binary57.Aux24Pairing
namespace Binary57.EightEven
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1850000

def atVector (c:Plane) : Plane→ₗ[F] F :=Binary60.dotLin c

theorem dual_vector (f:Plane→ₗ[F] F):∃ c:Plane,∀ w,f w=dot c w:=by
  let c:Plane:=fun i=>f (unit 2 i)
  refine ⟨c,fun w=>?_⟩
  calc
    _=f (∑ i:Fin 2,w i • unit 2 i):=congrArg f (decompose w).symm
    _=_:=by
      simp only [map_sum,map_smul,smul_eq_mul,dot,c]
      exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)

theorem affine_bit_basis (f:Plane→ₗ[F] F) :
    ∃ b:Bool,∃ Y:Plane≃ₗ[F] Plane,∀ u,f (Y u)=(if b then u 0 else 0) :=by
  by_cases h:f=0
  · exact ⟨false,LinearEquiv.refl _ _,fun w=>by rw [h]; rfl⟩
  obtain ⟨c,hc⟩:=dual_vector f
  have cn:c≠0:=by
    intro z
    apply h
    apply LinearMap.ext
    intro w
    rw [hc,z]
    simp [dot]
  have ex:∀ c:Plane,c≠0→∃ a b:Plane,dot c a=1 ∧ b≠0 ∧ dot c b=0:=by decide +kernel
  obtain ⟨a,b,ca,bn,cb⟩:=ex c cn
  have an:a≠0:=fun e=>by rw [e] at ca; exact (zero_ne_one : (0:F)≠1) (by simpa [dot] using ca)
  have ab:a≠b:=fun e=>one_ne_zero (ca.symm.trans (e ▸ cb))
  let P:=pairSpan a b
  have pi:Function.Injective P:=pairSpan_injective a b an bn ab
  let Y:=LinearEquiv.ofBijective P ⟨pi,Finite.surjective_of_injective pi⟩
  refine ⟨true,Y,fun w=>?_⟩
  change f (w 0 • a+w 1 • b)=w 0
  rw [map_add,map_smul,map_smul,hc a,hc b,ca,cb,smul_zero,add_zero,smul_eq_mul,mul_one]

theorem dual_change (Y:Plane≃ₗ[F] Plane):
    ∃ X:Plane≃ₗ[F] Plane,∀ x y,dot (X x) (Y y)=dot x y :=by
  let a:Plane→ₗ[F] F:=(LinearMap.proj (0:Fin 2)).comp Y.symm.toLinearMap
  let b:Plane→ₗ[F] F:=(LinearMap.proj (1:Fin 2)).comp Y.symm.toLinearMap
  obtain ⟨r,hr⟩:=dual_vector a
  obtain ⟨s,hs⟩:=dual_vector b
  let P:=pairSpan r s
  have e (x y:Plane):dot (P x) (Y y)=dot x y:=by
    change dot (x 0 • r+x 1 • s) (Y y)=dot x y
    rw [dot_add_left]
    have eq : ∀ a:F,∀ r y:Plane,dot (a • r) y=a*dot r y:=by decide +kernel
    rw [eq,eq,←hr,←hs]
    change x 0*(Y.symm (Y y)) 0+x 1*(Y.symm (Y y)) 1=dot x y
    rw [Y.symm_apply_apply]
    exact (by decide : ∀ x y:Plane,x 0*y 0+x 1*y 1=dot x y) _ _
  have pi:Function.Injective P:=by
    intro x z t
    have eq (y:Plane):dot x y=dot z y:=(e x y).symm.trans ((congrArg (fun x=>dot x (Y y)) t).trans (e z y))
    exact (by decide : ∀ x z:Plane,(∀ y:Plane,dot x y=dot z y)→x=z) x z eq
  exact ⟨LinearEquiv.ofBijective P ⟨pi,Finite.surjective_of_injective pi⟩,e⟩

end Binary57.EightEven
