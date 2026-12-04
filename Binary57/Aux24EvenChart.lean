import Binary57.Aux24EvenBlockMap
namespace Binary57.EightEven
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem perpendicular_section {n:ℕ} {T:Word 6→ₗ[F] Word n} (P:Word 6→ₗ[F] XY)
    (ker:P.ker=evaluationRadical T) (L:Submodule F (Word 6))
    (d:Module.finrank F L=4) (perp:Disjoint (evaluationRadical T) L):
    ∃ J:XY≃ₗ[F] L,∀ x,P (J x).val=x :=by
  let T0:=P.comp L.subtype
  have i:Function.Injective T0:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v h
    have r:v.val∈P.ker:=LinearMap.mem_ker.mpr h
    rw [ker] at r
    have n:v.val∈evaluationRadical T⊓L:=⟨r,v.property⟩
    rw [perp.eq_bot,Submodule.mem_bot] at n
    exact Subtype.ext n
  have s:Function.Surjective T0:=by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj i,d,Module.finrank_prod,Module.finrank_fin_fun]
  let E:=LinearEquiv.ofBijective T0 ⟨i,s⟩
  exact ⟨E.symm,fun x=>E.apply_symm_apply x⟩

structure EvenChart24 {C:BinaryCode 57} (D:Chart C 6 2) (T:ExcessEvaluation D 8)
    (L:Submodule F (Word 6)) where
  E:Layout≃ₗ[F] Word 6
  J:XY≃ₗ[F] L
  mix:XY→ₗ[F] Plane
  atL:∀ x,E (x,0)=(J x).val
  sAt:E (0,1)=D.markSum
  form:∀ x y r,D.qBase (E ((x,y),r))=anis x+anis y+anis r
  evalWeight:∀ x y r,wt (T.eval (E ((x,y),r)))=
    (if x=0 then 4*((mix (0,y)) 0+r 0).val else 2)+
    (if y=0 then 4*((mix (x,0)) 1+r 1).val else 2)

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 8} (B:Block44 T)

include B in
theorem aux24_even_chart (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (L:Submodule F (Word 6)) (dL:Module.finrank F L=4) (h:ℕ)
    (even:∀ x,2∣wt (T.eval x))
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks h p):
    Nonempty (EvenChart24 D T L) :=by
  obtain ⟨disj,orth⟩:=D.aux24_pulled_radical ev hr T.eval even L par
  let K:=evaluationRadical T.eval
  let P:Word 6→ₗ[F] XY:=(LinearMap.fst F XY Plane).comp B.E.symm.toLinearMap
  have ker:P.ker=K:=by
    ext x
    obtain ⟨y,rfl⟩:=B.E.surjective x
    rw [LinearMap.mem_ker]
    change (B.E.symm (B.E y)).1=0 ↔ B.E y∈K
    rw [B.E.symm_apply_apply,B.radical_coord]
  obtain ⟨J,Jproj⟩:=perpendicular_section P ker L dL disj
  let A:XY→ₗ[F] Plane:=((LinearMap.snd F XY Plane).comp B.E.symm.toLinearMap).comp
    (L.subtype.comp J.toLinearMap)
  have Jexpr (x:XY):B.E.symm (J x).val=(x,A x):=Prod.ext (Jproj x) rfl
  let shift:Layout≃ₗ[F] Layout := {
    toFun:=fun p=>(p.1,A p.1+p.2)
    invFun:=fun p=>(p.1,A p.1+p.2)
    left_inv:=by
      intro ⟨x,r⟩
      apply Prod.ext
      · rfl
      · change A x+(A x+r)=r
        funext i
        exact (by decide : ∀ a b:F,a+(a+b)=b) _ _
    right_inv:=by
      intro ⟨x,r⟩
      apply Prod.ext
      · rfl
      · change A x+(A x+r)=r
        funext i
        exact (by decide : ∀ a b:F,a+(a+b)=b) _ _
    map_add':=by
      intro x y
      apply Prod.ext
      · rfl
      · change A (x.1+y.1)+(x.2+y.2)=(A x.1+x.2)+(A y.1+y.2)
        rw [map_add]
        abel
    map_smul':=by
      intro c x
      apply Prod.ext
      · rfl
      · change A (c • x.1)+c • x.2=c • (A x.1+x.2)
        rw [map_smul,smul_add] }
  let E:=shift.trans B.E
  have expr (p:XY) (r:Plane):E (p,r)=B.E (p,A p+r):=rfl
  have lift (x:XY):E (x,0)=(J x).val:=by
    rw [expr,add_zero,←Jexpr,B.E.apply_symm_apply]
  have decomposition (p:XY) (r:Plane):E (p,r)=(J p).val+B.E (0,r):=by
    rw [expr,show (p,A p+r)=(p,A p)+(0,r) from (by simp),map_add,←Jexpr,B.E.apply_symm_apply]
  have rad (r:Plane):B.E (0,r)∈K:=(B.radical_coord _).mpr rfl
  have qRad (r:Plane):D.qBase (B.E (0,r))=anis r:=by
    by_cases z:r=0
    · rw [z,show ((0:XY),(0:Plane))=0 from rfl,map_zero]
      simp [qBase,halfBit,anis]
    · have n:B.E (0,r)∉L:=by
        intro k
        have t:B.E (0,r)∈K⊓L:=⟨rad r,k⟩
        rw [disj.eq_bot,Submodule.mem_bot] at t
        exact z (congrArg Prod.snd (B.E.map_eq_zero_iff.mp t))
      have w:=par (B.E (0,r))
      rw [B.radical_zero _ (rad r),if_neg n] at w
      exact ((by decide : ∀ q:F,0=q+1→q=1) _ w).trans
        (((by decide : ∀ r:Plane,r≠0→anis r=1) r z).symm)
  have full:T.eval (B.E (0,1))=fullEight:=by
    apply (Binary57.Cost.permute B.p).injective
    rw [B.commutes,block44_full]
    funext i
    rfl
  have es:B.E (0,1)=D.markSum:=
    (D.aux24_full_is_sum hk ev hi br hr empty h T L even par lawO _ full).1
  refine ⟨⟨E,J,A,lift,?_,fun x y r=>?_,fun x y r=>?_⟩⟩
  · rw [expr,map_zero,zero_add,es]
  · rw [decomposition,D.base_add ev,orth _ (rad r) _ (J (x,y)).property,add_zero,qRad]
    have q0:D.qBase (J (x,y)).val=anis x+anis y:=by
      have e:=par (J (x,y)).val
      rw [if_pos (J (x,y)).property,add_zero] at e
      have f:halfBit (T.eval (J (x,y)).val)=anis x+anis y:=by
        rw [←lift,expr,add_zero,B.half_coord]
      exact e.symm.trans f
    rw [q0]
  · rw [expr,B.wt_coord,block44_weight]
    by_cases a:x=0 <;> by_cases b:y=0 <;> simp [a,b]

end Binary57.EightEven
