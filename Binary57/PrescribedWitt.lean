import Binary57.Aux28SingularLifts
import Binary57.WittDuals
import Binary57.AnisotropicSplit4
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic Symplectic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 520000

private theorem coordinate_ker_eval {X:Type*} [AddCommGroup X] [Module F X]
    (B:DualPair X) (U T:Word 2→ₗ[F] X) (w:(coordinate B U T).ker):
    Isotropic.eval B U w.val=0 ∧ Isotropic.eval B T w.val=0 := by
  have h:coordinate B U T w.val=0:=w.property
  have h0:Isotropic.eval B U w.val=0:=congrArg Prod.snd h
  have h1:=congrArg Prod.fst h
  change Isotropic.eval B T w.val-Isotropic.eval B T (T (Isotropic.eval B U w.val))=0 at h1
  rw [h0,map_zero,map_zero,sub_zero] at h1
  exact ⟨h0,h1⟩

variable {C:BinaryCode 57} (D:Chart C 6 2)

 

theorem prescribed_witt (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2)
    (a b:Word 6) (an:a≠0) (bn:b≠0) (ab:a≠b) (a0:D.qBase a=0) (b0:D.qBase b=0)
    (pair:D.quotientPair a b=0) :
    ∃ E:((Word 2×Word 2)×Word 2)≃ₗ[F] Word 6,
      (∀ k,E ((k,0),0)=pairSpan a b k) ∧
      ∀ k l w,D.qBase (E ((k,l),w))=dot k l+anis w := by
  let B:=D.quotientPair
  let q:=D.qBase
  have sym (x y:Word 6):B x y=B y x:=dot_comm _ _
  have alt (x:Word 6):B x x=0:=alternating ev (D.word x 0)
  have qa (x y:Word 6):q (x+y)=q x+q y+B x y:=D.base_add_symm ev x y
  have q0:q 0=0:=by simp [q,qBase,halfBit]
  obtain ⟨u,v,u0,v0,au,bu,av,bv,uv⟩:=singular_duals B sym alt (D.quotientPair_inj hr) q qa q0 a b an bn ab a0 b0 pair
  let U:=pairSpan a b
  let T:=pairSpan u v
  have Uf (k:Word 2):U k=k 0 • a+k 1 • b:=rfl
  have Tf (k:Word 2):T k=k 0 • u+k 1 • v:=rfl
  have singular (x y:Word 6) (x0:q x=0) (y0:q y=0) (o:B x y=0) (k:Word 2):
      q (k 0 • x+k 1 • y)=0 := by
    rcases Binary60.Low.bitCases (k 0) with i|i <;> rcases Binary60.Low.bitCases (k 1) with j|j <;>
      simp only [i,j,zero_smul,one_smul,zero_add,add_zero,q0,x0,y0,qa,o]
  have uq (k:Word 2):q (U k)=0:=singular a b a0 b0 pair k
  have tq (k:Word 2):q (T k)=0:=singular u v u0 v0 uv k
  have ortho (x y:Word 2):B (U x) (U y)=0:=by
    have p:=qa (U x) (U y)
    rw [←map_add,uq,uq,uq,zero_add,zero_add] at p
    exact p.symm
  have orthoT (x y:Word 2):B (T x) (T y)=0:=by
    have p:=qa (T x) (T y)
    rw [←map_add,tq,tq,tq,zero_add,zero_add] at p
    exact p.symm
  have cross (x y:Word 2):B (U x) (T y)=dot x y:=by
    rw [Uf,Tf,show dot x y=x 0*y 0+x 1*y 1 by simp [dot,Fin.sum_univ_two]]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      au,av,bu,bv,mul_one,mul_zero,add_zero,zero_add]
    ring
  have dual (x:Word 2):Isotropic.eval B U (T x)=x:=by
    funext i
    change B (U (unit 2 i)) (T x)=x i
    rw [cross]
    simp [dot,unit,Pi.single_apply,ite_mul]
  let W:= (coordinate B U T).ker
  let e:=split B U T sym ortho dual
  have dim:Module.finrank F W=2:=by
    have h:=e.finrank_eq
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_fin_fun] at h
    change 2+2+Module.finrank F W=6 at h
    exact Nat.add_left_cancel (show (2+2)+Module.finrank F W=(2+2)+2 from h)
  have W0 (w:W):Isotropic.eval B U w.val=0:=(coordinate_ker_eval B U T w).1
  have W1 (w:W):Isotropic.eval B T w.val=0:=(coordinate_ker_eval B U T w).2
  have up (w:W) (k:Word 2):B w.val (U k)=0:=by
    rw [eval_total B U sym,W0]; simp [dot]
  have tp (w:W) (k:Word 2):B w.val (T k)=0:=by
    rw [eval_total B T sym,W1]; simp [dot]
  have Kdim:Module.finrank F U.range=2:=by
    rw [LinearMap.finrank_range_of_inj (pairSpan_injective a b an bn ab),Module.finrank_fin_fun]
  have Kq (k:U.range):q k.val=0:=by obtain ⟨x,h⟩:=k.property; rw [←h,uq]
  have Wq (w:W) (ne:w≠0):q w.val=1:=by
    apply D.two_kernel_perp_high hk ev br hr U.range Kdim Kq w.val
    · rintro ⟨k,h⟩
      have z:=coordinate_lift B U T sym ortho dual k 0
      change coordinate B U T (U k+T 0)=(k,0) at z
      rw [map_zero,add_zero,h,show coordinate B U T w.val=0 from w.property] at z
      have k0:k=0:=(congrArg Prod.fst z).symm
      rw [k0,map_zero] at h
      exact ne (Subtype.ext h.symm)
    · intro k
      obtain ⟨x,eq⟩:=k.property
      rw [←eq,sym]
      exact up w x
  let J:Word 2≃ₗ[F] W:=LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun,dim])
  have jq (w:Word 2):q (J w).val=anis w:=by
    by_cases w0:w=0
    · rw [w0,map_zero,Submodule.coe_zero,q0]; decide
    · rw [Wq _ (J.map_ne_zero_iff.mpr w0)]
      exact (by decide : ∀ w:Word 2,w≠0→anis w=1) w w0 |>.symm
  let E:=((LinearEquiv.refl F (Word 2×Word 2)).prodCongr J).trans e
  have eval (k l w:Word 2):E ((k,l),w)=U k+T l+(J w).val:=rfl
  refine ⟨E,fun k=>?_,fun k l w=>?_⟩
  · rw [eval,map_zero,map_zero,Submodule.coe_zero,add_zero,add_zero]
  · rw [eval]
    change q (U k+T l+(J w).val)=dot k l+anis w
    rw [qa,qa,uq,tq,cross,jq,sym (U k+T l),map_add,up,tp,
      zero_add,zero_add,add_zero]

end Binary57.Chart
