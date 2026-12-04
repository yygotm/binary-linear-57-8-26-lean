import Binary57.PrescribedWitt
import Binary57.NineAux28Canonical
import Binary57.Aux28SingularMarks
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2350000

variable {C:BinaryCode 57} (D:Chart C 6 2)

structure NineSing28 (T:ExcessEvaluation D 5) where
  E:((Word 2×Word 2)×Word 2)≃ₗ[F] Word 6
  q:∀ k l w,D.qBase (E ((k,l),w))=dot k l+anis w
  P:(Word 2×Word 2)≃ₗ[F] NineQuotient28.evenFive
  P_eq:∀ k l w,(P (l,w)).val=T.eval (E ((k,l),w))

set_option maxHeartbeats 480000 in
theorem singular28_chart (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (T:ExcessEvaluation D 5)
    (even:∀ x,2∣wt (T.eval x)) (dim:Module.finrank F T.eval.ker=2)
    (q:∀ x:T.eval.ker,D.qBase x.val=0) : Nonempty (NineSing28 D T) := by
  let K:=T.eval.ker
  let A:Word 2 ≃ₗ[F] K:=LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun,dim])
  let a:=A (unit 2 0)
  let b:=A (unit 2 1)
  have ab:a.val≠b.val:=fun e=>(by decide : unit 2 0≠unit 2 1) (A.injective (Subtype.ext e))
  have an:a.val≠0:=fun e=>(by decide : unit 2 0≠0) (A.map_eq_zero_iff.mp (Subtype.ext e))
  have bn:b.val≠0:=fun e=>(by decide : unit 2 1≠0) (A.map_eq_zero_iff.mp (Subtype.ext e))
  have pa:D.quotientPair a.val b.val=0:=by
    have h:=D.base_add_symm ev a.val b.val
    rw [show a.val+b.val=(a+b).val from rfl,q (a+b),q a,q b,zero_add,zero_add] at h
    exact h.symm
  obtain ⟨E,atK,form⟩:=D.prescribed_witt hk ev br hr a.val b.val an bn ab (q a) (q b) pa
  have axis (k:Word 2):E ((k,0),0)=(A k).val:=by
    rw [atK]
    have w:k=k 0 • unit 2 0+k 1 • unit 2 1:=(decompose k).symm.trans (by rw [Fin.sum_univ_two])
    conv_rhs => rw [w,map_add,map_smul,map_smul]
    rfl
  have eval_law (k l w:Word 2):T.eval (E ((k,l),w))=T.eval (E ((0,l),w)):=by
    rw [show ((k,l),w)=((k,0),0)+((0,l),w) by simp,map_add,map_add,axis,
      LinearMap.mem_ker.mp (A k).property,zero_add]
  let I : (Word 2×Word 2)→ₗ[F] ((Word 2×Word 2)×Word 2) := {
    toFun := fun (x:Word 2×Word 2)=>((0,x.1),x.2)
    map_add' := by intro x y; simp
    map_smul' := by intro a x; simp }
  let F0:=T.eval.comp (E.toLinearMap.comp I)
  have inj0:Function.Injective F0:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨l,w⟩ zero
    have z:T.eval (E ((0,l),w))=0:=zero
    have h:E ((0,l),w)∈K:=LinearMap.mem_ker.mpr z
    let x:K:=⟨E ((0,l),w),h⟩
    obtain ⟨k,e⟩:=A.surjective x
    have v:E ((k,0),0)=E ((0,l),w):=(axis k).trans (congrArg Subtype.val e)
    have er:=E.injective v
    exact Prod.ext (congrArg (fun t:((Word 2×Word 2)×Word 2)=>t.1.2) er).symm
      (congrArg Prod.snd er).symm
  let P:=F0.codRestrict NineQuotient28.evenFive
    (fun x=>(NineQuotient28.mem_evenFive _).mpr (even (E ((0,x.1),x.2))))
  have val (x:Word 2×Word 2):(P x).val=F0 x:=rfl
  have inj:Function.Injective P:=by
    intro x y e
    have w:=congrArg (fun z:NineQuotient28.evenFive=>z.val) e
    rw [val,val] at w
    exact inj0 w
  have dimP:Module.finrank F P.range=Module.finrank F NineQuotient28.evenFive:=by
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,Module.finrank_fin_fun,NineQuotient28.even_five_dim]
  let J:=LinearEquiv.ofBijective P ⟨inj,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq dimP)⟩
  exact ⟨⟨E,form,J,fun k l w=>(eval_law k l w).symm⟩⟩

namespace NineSing28
variable {D} {T:ExcessEvaluation D 5} (H:NineSing28 D T)

theorem exactly_one_high_orthogonal
    (hr:Module.finrank F (radical C)=2) (hf:full C)
    (m:D.nConst=9) (ns:D.markSum≠0) (Q:Word 6→F)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 4 x)
    (isBit:∀ x,D.signedMarks 4 x=0 ∨ D.signedMarks 4 x=1) :
    ((Finset.univ:Finset (Word 2)).filter (fun w=>wt (H.P (0,w)).val=4)).card=1 := by
  let X:Finset (Word 2×Word 2):=Finset.univ.filter (fun p=>wt (H.P p).val=4)
  have card:X.card=5:=by
    have inj:Function.Injective (fun p=>(H.P p).val):=fun a b eq=>H.P.injective (Subtype.ext eq)
    have eq:X.image (fun p=>(H.P p).val)=NineQuotient28.highFive:=by
      ext y
      simp only [X,NineQuotient28.highFive,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨p,h,rfl⟩; exact h
      · intro h
        have ey:y∈NineQuotient28.evenFive:=(NineQuotient28.mem_evenFive _).mpr (by rw [h]; decide)
        obtain ⟨p,e⟩:=H.P.surjective ⟨y,ey⟩
        have pval:(H.P p).val=y:=congrArg Subtype.val e
        exact ⟨p,pval.symm ▸ h,pval⟩
    rw [←Finset.card_image_of_injective _ inj,eq,NineQuotient28.high_five_card]
  let Y:=D.signedMarks 4
  have Ytotal:(∑ x:Word 6,Y x)=8:=by
    rw [D.signed_mass 4 m]
    decide
  have four (w:Word 5):wt w≠6:=by
    have e:wt w≤5:=(Finset.card_filter_le _ _).trans (by decide)
    omega
  have wtY (k l w:Word 2):Y (H.E ((k,l),w))=
      if wt (H.P (l,w)).val=4 ∧ dot k l+anis w=0 then 1 else 0:=by
    unfold Y
    rw [D.auxiliary28_selected T Q (by decide) hr hf 4 ns law isBit,H.q,←H.P_eq]
    simp only [four,false_or]
  have lift (l w:Word 2):
      (∑ k:Word 2,Y (H.E ((k,l),w)))=
        if wt (H.P (l,w)).val=4 ∧ l≠0 then 2 else 0 := by
    simp only [wtY]
    by_cases wx:wt (H.P (l,w)).val=4
    · have xnz:(l,w)≠0:=by
        intro e
        rw [e,map_zero,Submodule.coe_zero,show wt (0:Word 5)=0 by decide] at wx
        omega
      simp only [wx,true_and]
      exact (by decide +kernel : ∀ l w:Word 2,(l,w)≠0 →
        (∑ k:Word 2,if dot k l+anis w=0 then (1:ℤ) else 0)=if l≠0 then 2 else 0) _ _ xnz
    · simp [wx]
  let f (k:Word 2) (p:Word 2×Word 2):ℤ:=Y (H.E ((k,p.1),p.2))
  have sum:(∑ p:Word 2×Word 2,∑ k:Word 2,f k p)=8:=by
    have n:=Equiv.sum_comp H.E.toEquiv Y
    rw [Ytotal,Fintype.sum_prod_type,Fintype.sum_prod_type] at n
    rw [Finset.sum_comm]
    have g (k:Word 2):(∑ p:Word 2×Word 2,f k p)=∑ l:Word 2,∑ w:Word 2,f k (l,w):=Fintype.sum_prod_type _
    simp only [g,f]
    exact n
  have e (p:Word 2×Word 2):(∑ k:Word 2,f k p)=if p∈X ∧ p.1≠0 then 2 else 0:=by
    simpa only [f,X,Finset.mem_filter,Finset.mem_univ,true_and] using lift p.1 p.2
  simp only [e,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at sum
  rw [show (Finset.univ.filter (fun p=>p∈X ∧ p.1≠0))=X.filter (fun p=>p.1≠0) by ext p; simp] at sum
  have u:((X.filter (fun p=>p.1≠0)).card:ℤ)=4:=by omega
  have c:=Finset.card_filter_add_card_filter_not (s:=X) (fun p:Word 2×Word 2=>p.1=0)
  have low: (X.filter (fun p=>p.1=0)).card=1:=by
    change (X.filter (fun p=>p.1=0)).card+(X.filter (fun p=>p.1≠0)).card=X.card at c
    omega
  let inc:Word 2↪Word 2×Word 2:=⟨fun x=>(0,x),fun a b h=>congrArg Prod.snd h⟩
  have eq: ((Finset.univ:Finset (Word 2)).filter (fun w=>wt (H.P (0,w)).val=4)).map inc=
      X.filter (fun p=>p.1=0):=by
    ext p
    obtain ⟨a,b⟩:=p
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,X]
    constructor
    · rintro ⟨x,w,h⟩
      change ((0:Word 2),x)=(a,b) at h
      cases h
      exact ⟨w,rfl⟩
    · rintro ⟨w,rfl⟩
      exact ⟨b,w,rfl⟩
  rw [←eq,Finset.card_map] at low
  exact low

end NineSing28
end Binary57.Chart
