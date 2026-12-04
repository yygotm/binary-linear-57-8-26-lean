import Binary57.OddBlockGeometry
import Binary57.ExcessEvaluation
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def bLinear (u:Word 6):Word 6→ₗ[F] F :=
  (Binary60.dotLin (blockEmbed u)).comp blockEmbed

theorem bLinear_apply (u x:Word 6):bLinear u x=bPair u x:=dot_comm _ _

theorem bLinear_surjective : Function.Surjective bLinear := by
  intro l
  have e : ∀ v:Word 6,∃ u:Word 6,∀ i:Fin 6,bPair u (unit 6 i)=v i:=by decide +kernel
  obtain ⟨u,h⟩:=e (fun i=>l (unit 6 i))
  refine ⟨u,LinearMap.ext (fun x=>?_ )⟩
  conv_lhs => rw [←decompose x]
  conv_rhs => rw [←decompose x]
  simp only [map_sum,map_smul,bLinear_apply,h]

theorem plane_checks (L:Submodule F (Word 6)) (dim:Module.finrank F L=4) :
    ∃ u v:Word 6,u≠0 ∧ v≠0 ∧ u≠v ∧
       Function.Surjective (fun x:Word 6=>(bPair u x,bPair v x)) ∧
       (∀ x:Word 6,x∈L ↔ bPair u x=0 ∧ bPair v x=0) := by
  have e:=L.finrank_quotient_add_finrank
  rw [Module.finrank_fin_fun,dim] at e
  have f:Module.finrank F (Word 6 ⧸ L)=2:=by omega
  let J: (Word 6 ⧸ L) ≃ₗ[F] F×F:=
    LinearEquiv.ofFinrankEq _ _ (by rw [f,Module.finrank_prod,Module.finrank_self])
  let P := J.toLinearMap.comp L.mkQ
  obtain ⟨u,hu⟩:=bLinear_surjective ((LinearMap.fst F F F).comp P)
  obtain ⟨v,hv⟩:=bLinear_surjective ((LinearMap.snd F F F).comp P)
  have h (x:Word 6):P x=(bPair u x,bPair v x):=by
    exact Prod.ext ((DFunLike.congr_fun hu x).symm.trans (bLinear_apply _ _))
      ((DFunLike.congr_fun hv x).symm.trans (bLinear_apply _ _))
  have surj:Function.Surjective (fun x:Word 6=>(bPair u x,bPair v x)):=by
    intro y
    obtain ⟨x,e⟩:=J.surjective y
    obtain ⟨w,hw⟩:=Submodule.mkQ_surjective L x
    exact ⟨w,(h w).symm.trans (show P w=y by change J (L.mkQ w)=y; rw [hw,e])⟩
  obtain ⟨r,hr⟩:=surj (1,0)
  obtain ⟨s,hs⟩:=surj (0,1)
  have r1:bPair u r=1:=congrArg Prod.fst hr
  have r0:bPair v r=0:=congrArg Prod.snd hr
  have s1:bPair v s=1:=congrArg Prod.snd hs
  have z : ∀ x:Word 6,bPair 0 x=0:=by intro x; simp [bPair,dot]
  refine ⟨u,v,fun k=>?_,fun k=>?_,fun k=>?_,surj,fun x=>?_⟩
  · rw [k,z] at r1
    exact zero_ne_one r1
  · rw [k,z] at s1
    exact zero_ne_one s1
  · rw [k,r0] at r1
    exact zero_ne_one r1
  · have :x∈L↔P x=0:=by
      change _↔J (L.mkQ x)=0
      rw [J.map_eq_zero_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    rw [this,h]
    exact Prod.mk_eq_zero

def changeForm (u v:Word 6) (x:Word 6):F:=if bPair u x=0 ∧ bPair v x=0 then 0 else 1

theorem change_polar (u v x y:Word 6):
    changeForm u v (x+y)=changeForm u v x+changeForm u v y+
      bPair u x*bPair v y+bPair v x*bPair u y := by
  rw [changeForm,changeForm,changeForm,bPair_comm u (x+y),bPair_comm v (x+y),bPair_left,bPair_left,
    bPair_comm x u,bPair_comm x v,bPair_comm y u,bPair_comm y v]
  exact (by decide : ∀ a b c d:F,
    (if a+b=0 ∧ c+d=0 then (0:F) else 1)=
      (if a=0 ∧ c=0 then 0 else 1)+(if b=0 ∧ d=0 then 0 else 1)+a*d+c*b) _ _ _ _

theorem twist_checks {C:BinaryCode 57} (D:Chart C 6 2) (E:Word 6≃ₗ[F] Word 6)
    (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (u v:Word 6) (un:u≠0)
    (polar:∀ x:Word 6,D.qBase (E x)=bForm x+changeForm u v x) :
    bPair u v=0 := by
  by_contra! bad
  have b1:bPair u v=1:=(Binary60.Low.bitCases _).resolve_left bad
  have cb (x:Word 6):
      D.quotientPair (E u) (E x)=bPair u x+bPair u u*bPair v x+bPair v u*bPair u x:=by
    have eq:=polar (u+x)
    rw [map_add,D.base_add_symm ev,polar u,polar x,bForm_add,change_polar] at eq
    linear_combination eq
  have zero:D.quotientPair (E u)=0:=by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩:=E.surjective x
    change D.quotientPair (E u) (E y)=0
    rw [cb,bPair_alt,bPair_comm v u,b1,zero_mul,add_zero,one_mul,CharTwo.add_self_eq_zero]
  exact un (E.map_eq_zero_iff.mp (D.quotientPair_inj hr (zero.trans (map_zero _).symm)))

theorem shift_checks (u v x:Word 6) (p:bPair u v=0):
    changeForm u v (x+u)=changeForm u v x ∧ changeForm u v (x+v)=changeForm u v x := by
  have z:bPair v u=0:=(bPair_comm v u).trans p
  have h (a x b:Word 6):bPair a (x+b)=bPair a x+bPair a b:=by
    rw [bPair_comm a _,bPair_left,bPair_comm x a,bPair_comm b a]
  simp only [changeForm,h,bPair_alt,p,z,add_zero,and_self]

theorem nonsingular_check (u v:Word 6) (b0:bPair u v=0)
    (g:(∑ x:Word 6,sign (bForm x+changeForm u v x))= -8):
    bForm u=1 ∨ bForm v=1 := by
  by_contra! a
  have hu:bForm u=0:=(Binary60.Low.bitCases _).resolve_right a.1
  have hv:bForm v=0:=(Binary60.Low.bitCases _).resolve_right a.2
  let U:Finset (Word 6):=Finset.univ.filter (fun x=>bPair u x=1)
  let V:Finset (Word 6):=Finset.univ.filter (fun x=>bPair u x=0 ∧ bPair v x=1)
  have stableU (x:Word 6):x+u∈U ↔ x∈U := by
    simp only [U,Finset.mem_filter,Finset.mem_univ,true_and,
      bPair_comm u (x+u),bPair_left,bPair_alt,add_zero,bPair_comm x u]
  have stableV (x:Word 6):x+v∈V ↔ x∈V := by
    simp only [V,Finset.mem_filter,Finset.mem_univ,true_and,bPair_comm u (x+v),
      bPair_comm v (x+v),bPair_left,bPair_alt,bPair_comm v u,b0,add_zero,bPair_comm x u,bPair_comm x v]
  have cancel (S:Finset (Word 6)) (a:Word 6) (move:∀ x,x+a∈S ↔ x∈S)
      (neg:∀ x∈S,sign (bForm (x+a))= -sign (bForm x)):
      ∑ x∈S,sign (bForm x)=0 := by
    have eq:=Equiv.sum_comp (Equiv.addRight a) (fun x:Word 6=>if x∈S then sign (bForm x) else 0)
    change (∑ x:Word 6,if x+a∈S then sign (bForm (x+a)) else 0)=
      ∑ x:Word 6,if x∈S then sign (bForm x) else 0 at eq
    simp only [move] at eq
    have r (x:Word 6):(if x∈S then sign (bForm (x+a)) else 0)=
        (if x∈S then -sign (bForm x) else 0):=by
      by_cases t:x∈S
      · rw [if_pos t,if_pos t,neg x t]
      · rw [if_neg t,if_neg t]
    simp only [r,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_neg_distrib] at eq
    omega
  have s1:=cancel U u stableU (fun x mx=>by
    have k:bPair u x=1:=(Finset.mem_filter.mp mx).2
    rw [bForm_add,hu,add_zero,bPair_comm,k,sign_add,show sign (1:F)= -1 by decide]
    ring)
  have s2:=cancel V v stableV (fun x mx=>by
    have k:bPair v x=1:=(Finset.mem_filter.mp mx).2.2
    rw [bForm_add,hv,add_zero,bPair_comm,k,sign_add,show sign (1:F)= -1 by decide]
    ring)
  have eq (x:Word 6):sign (bForm x+changeForm u v x)=sign (bForm x)-
      2*(if x∈U then sign (bForm x) else 0)-2*(if x∈V then sign (bForm x) else 0):=by
    unfold U V
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,changeForm]
    exact (by decide : ∀ a b c:F,
      sign (a+(if b=0 ∧ c=0 then 0 else 1))=sign a-2*(if b=1 then sign a else 0)-
      2*(if b=0 ∧ c=1 then sign a else 0)) _ _ _
  simp only [eq,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,bForm_neg,s1,s2] at g
  omega
end Binary57.EightOdd
