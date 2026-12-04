import Binary57.PrescribedWitt
import Binary57.WittQuotientLift
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem quotient_witt_four (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2)
    (P:Word 6→ₗ[F] (Plane×Plane)) (psur:Function.Surjective P)
    (zero:∀ x:P.ker,D.qBase x.val=0) :
    ∃ (E:Space≃ₗ[F] Word 6) (Q:(Plane×Plane)≃ₗ[F] (Plane×Plane)),
      (∀ x,D.qBase (E x)=WittCoordinates.form x) ∧
      ∀ k l w:Plane,P (E ((k,l),w))=Q (l,w) := by
  let K:=P.ker
  have dim:Module.finrank F K=2:=by
    have h:=P.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr psur,finrank_top,Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_fin_fun] at h
    exact Nat.add_left_cancel (show 2+2+Module.finrank F K=2+2+2 from h)
  let A:Word 2≃ₗ[F] K:=LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun,dim])
  let a:=A (unit 2 0)
  let b:=A (unit 2 1)
  have ab:a.val≠b.val:=fun e=>(by decide : unit 2 0≠unit 2 1) (A.injective (Subtype.ext e))
  have an:a.val≠0:=fun e=>(by decide : unit 2 0≠0) (A.map_eq_zero_iff.mp (Subtype.ext e))
  have bn:b.val≠0:=fun e=>(by decide : unit 2 1≠0) (A.map_eq_zero_iff.mp (Subtype.ext e))
  have ap:D.quotientPair a.val b.val=0:=by
    have h:=D.base_add_symm ev a.val b.val
    rw [show a.val+b.val=(a+b).val from rfl,zero (a+b),zero a,zero b,zero_add,zero_add] at h
    exact h.symm
  obtain ⟨E,K0,q⟩:=D.prescribed_witt hk ev br hr a.val b.val an bn ab (zero a) (zero b) ap
  have ak (k:Word 2):E ((k,0),0)=(A k).val:=by
    rw [K0]
    have w:k=k 0 • unit 2 0+k 1 • unit 2 1:=(decompose k).symm.trans (by rw [Fin.sum_univ_two])
    conv_rhs => rw [w,map_add,map_smul,map_smul]
    rfl
  have eval (k l w:Word 2):P (E ((k,l),w))=P (E ((0,l),w)):=by
    rw [show ((k,l),w)=((k,0),0)+((0,l),w) by simp,map_add,map_add,ak,
      LinearMap.mem_ker.mp (A k).property,zero_add]
  let incl : (Plane×Plane)→ₗ[F] Space := {
    toFun := fun (x:Plane×Plane)=>((0,x.1),x.2)
    map_add' := by intro x y; simp
    map_smul' := by intro c x; simp }
  let Q:=P.comp (E.toLinearMap.comp incl)
  have sq:Function.Surjective Q:=by
    intro x
    obtain ⟨a,ha⟩:=psur x
    obtain ⟨⟨⟨k,l⟩,w⟩,rfl⟩:=E.surjective a
    refine ⟨(l,w),?_⟩
    change P (E ((0,l),w))=x
    exact (eval k l w).symm.trans ha
  let B:=LinearEquiv.ofBijective Q ⟨Finite.injective_iff_surjective.mpr sq,sq⟩
  exact ⟨E,B,fun ⟨⟨k,l⟩,w⟩=>q k l w,eval⟩

end Binary57.Chart
