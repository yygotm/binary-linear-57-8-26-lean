import Binary57.ExceptionAffine
namespace Binary57.Marks.ExceptionPlane
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
private theorem kernel_affine_four {G : Type*} [AddCommGroup G] [Module F G] [FiniteDimensional F G]
    [Fintype G] (q l:G→ₗ[F] F) (h:Module.finrank F q.ker≤3) (v:Fin 4→G)
    (inj:Function.Injective v) (zero:∀ i,q (v i)=0) (one:∀ i,l (v i)=1) :
    v 0+v 1+v 2+v 3=0 := by
  classical
  let u (i:Fin 4):q.ker:=⟨v i,zero i⟩
  have ui:Function.Injective u:=fun i j z=>inj (congrArg (fun x:q.ker=>x.val) z)
  have nn (i j:Fin 4) (n:i≠j):u i≠u j:=ui.ne n
  have lu (i:Fin 4):(l.comp q.ker.subtype) (u i)=1:=one i
  have eq := affine_four_submodule q.ker h (l.comp q.ker.subtype) (u 0) (u 1) (u 2) (u 3)
    (nn 0 1 (by decide)) (nn 0 2 (by decide)) (nn 0 3 (by decide))
    (nn 1 2 (by decide)) (nn 1 3 (by decide)) (nn 2 3 (by decide)) (lu 0) (lu 1) (lu 2) (lu 3)
  exact congrArg (fun x:q.ker=>x.val) eq

 
theorem affine_on_submodule {G : Type*} [AddCommGroup G] [Module F G] [FiniteDimensional F G]
    [Fintype G] (R:Submodule F G) (q:R→ₗ[F] F) (dim:Module.finrank F R≤4) (nz:q≠0)
    (l:G→ₗ[F] F) (v:Fin 4→G) (inj:Function.Injective v)
    (inside:∀ i,v i∈R) (zero:∀ i,q ⟨v i,inside i⟩=0) (one:∀ i,l (v i)=1) :
    v 0+v 1+v 2+v 3=0 := by
  have d:=Module.Dual.finrank_ker_add_one_of_ne_zero nz
  have h:Module.finrank F q.ker≤3:=by omega
  let u (i:Fin 4):R:=⟨v i,inside i⟩
  have ui:Function.Injective u:=fun i j z=>inj (congrArg (fun x:R=>x.val) z)
  have l1 (i:Fin 4):(l.comp R.subtype) (u i)=1:=one i
  have eq: u 0+u 1+u 2+u 3=0 := kernel_affine_four q (l.comp R.subtype) h u ui zero l1
  change R.subtype (u 0)+R.subtype (u 1)+R.subtype (u 2)+R.subtype (u 3)=0
  rw [←map_add,←map_add,←map_add,eq,map_zero]
end Binary57.Marks.ExceptionPlane
