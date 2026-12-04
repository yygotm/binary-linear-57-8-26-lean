import Binary57.Aux24Selection
import Binary57.EightFullRestriction
import Binary57.OddBlockChecks
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem aux24_evaluation_injective {n:ℕ} (h:ℕ) (odd:h≠6) (T:ExcessEvaluation D n)
    (L:Submodule F (Word 6))
    (ker:∀ p,T.eval p=0→p=0 ∨ (p=D.markSum ∧ h=6 ∧ p∉L)):
    Function.Injective T.eval :=by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x z
  exact (ker x z).resolve_right (fun a=>odd a.2.1)

theorem aux24_full_is_sum (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (h:ℕ) (T:ExcessEvaluation D 8) (L:Submodule F (Word 6))
    (even:∀ x,2∣wt (T.eval x))
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks h p)
    (x:Word 6) (e:T.eval x=fullEight):
    x=D.markSum ∧ eps h=1 ∧ x∉L :=by
  obtain ⟨out,q⟩:=D.full_eight_off ev hr T.eval even L par x e
  have r:=lawO x out
  rw [e,show wt fullEight=8 by decide,q,ZMod.val_one,signedMarks,
    D.mark_singular hk ev br hi hr empty x q,zero_add,atom] at r
  by_cases z:x=D.markSum
  · rw [if_pos z,mul_one] at r
    exact ⟨z,by omega,out⟩
  · rw [if_neg z,mul_zero] at r
    omega

theorem aux24_thirteen_odd (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (T:ExcessEvaluation D 8) (L:Submodule F (Word 6)) (inj:Function.Injective T.eval)
    (even:∀ x,2∣wt (T.eval x))
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks 6 p):
    ∃ a:Word 8,wt a=3 ∧
      (∀ x:Word 8,x∈T.eval.range↔dot a x=0 ∧ dot fullEight x=0) :=by
  obtain ⟨a,size,range⟩:=D.eight_blocks T hr inj even
  refine ⟨a,size.resolve_right (fun hs=>?_),range⟩
  obtain ⟨x,e⟩:=D.eight_full_exists T a hs range
  have n:eps 6=1:=(D.aux24_full_is_sum hk ev hi br hr empty 6 T L even par lawO x e).2.1
  exact (by decide : eps 6≠1) n

theorem aux24_odd_coordinates (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (T:ExcessEvaluation D 8) (L:Submodule F (Word 6))
    (dim:Module.finrank F L=4) (inj:Function.Injective T.eval)
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1)) (a:Word 8) (wa:wt a=3)
    (range:∀ x:Word 8,x∈T.eval.range↔dot a x=0 ∧ dot fullEight x=0):
    ∃ (E:Word 6≃ₗ[F] Word 6) (p:Equiv.Perm (Fin 8)) (u v:Word 6),
      u≠0 ∧ v≠0 ∧ u≠v ∧ EightOdd.bPair u v=0 ∧
      (EightOdd.bForm u=1 ∨ EightOdd.bForm v=1) ∧
      (∀ x,Binary57.Cost.permute p (T.eval (E x))=EightOdd.blockEmbed x) ∧
      (∀ x,E x∈L↔EightOdd.bPair u x=0 ∧ EightOdd.bPair v x=0) ∧
      ∀ x,D.qBase (E x)=EightOdd.bForm x+EightOdd.changeForm u v x :=by
  obtain ⟨E,p,law⟩:=EightOdd.standardize_eval T inj a wa range
  let U:=L.comap E.toLinearMap
  have d:Module.finrank F U=4:=by
    rw [←dim]
    let A:U→ₗ[F] L:=(E.toLinearMap.comp U.subtype).codRestrict L (fun x=>x.property)
    have i:Function.Injective A:=fun a b z=>Subtype.ext (E.injective (congrArg Subtype.val z))
    have s:Function.Surjective A:=by
      intro x
      have y:E (E.symm x.val)=x.val:=E.apply_symm_apply _
      refine ⟨⟨E.symm x.val,?_⟩,Subtype.ext y⟩
      change E (E.symm x.val)∈L
      rw [y]
      exact x.property
    exact (LinearEquiv.ofBijective A ⟨i,s⟩).finrank_eq
  obtain ⟨u,v,nu,nv,uv,sur,checks⟩:=EightOdd.plane_checks U d
  have hc (x:Word 6):E x∈L↔EightOdd.bPair u x=0 ∧ EightOdd.bPair v x=0:=checks x
  have q (x:Word 6):D.qBase (E x)=EightOdd.bForm x+EightOdd.changeForm u v x:=by
    have e:=par (E x)
    have wt0:halfBit (T.eval (E x))=EightOdd.bForm x:=by
      have eq:wt (T.eval (E x))=wt (EightOdd.blockEmbed x):=by rw [←law,EightOdd.permute_weight]
      exact congrArg (fun n:ℕ=>((n/2:ℕ):F)) eq
    rw [wt0] at e
    unfold EightOdd.changeForm
    exact (by decide : ∀ a b c:F,a=b+c→b=a+c) _ _ _ (e.trans (congrArg (D.qBase (E x)+·) (if_congr (hc x) rfl rfl)))
  have p0:=EightOdd.twist_checks D E ev hr u v nu q
  have gauss:=D.sign_plane hk ev (by omega : delta C≠128)
  rw [br] at gauss
  have g:(∑ x:Word 6,sign (EightOdd.bForm x+EightOdd.changeForm u v x))= -8:=by
    simp only [←q]
    have e: (∑ x:Word 6,sign (D.qBase (E x)))=∑ x:Word 6,sign (D.qBase x):=
      Equiv.sum_comp E.toEquiv (fun x:Word 6=>sign (D.qBase x))
    rw [e]
    omega
  exact ⟨E,p,u,v,nu,nv,uv,p0,EightOdd.nonsingular_check u v p0 g,law,hc,q⟩

end Binary57.Chart
