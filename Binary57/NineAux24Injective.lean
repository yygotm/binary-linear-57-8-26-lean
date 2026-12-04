import Binary57.SevenMaxCheck
import Binary57.NineAux24BlockMap
namespace Binary57.NineAux24
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic Symplectic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

structure FullSeven {C:BinaryCode 57} {D:Chart C 6 2} (T:ExcessEvaluation D 7) where
  E:Word 6≃ₗ[F] Word 6
  commutes:∀ x,T.eval (E x)=evenSeven x

theorem full_seven {C:BinaryCode 57} {D:Chart C 6 2} (T:ExcessEvaluation D 7)
    (r:Module.finrank F T.eval.range=6) (par:∀ x,2∣wt (T.eval x)):Nonempty (FullSeven T) :=by
  have inj:Function.Injective T.eval:=by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have h:=T.eval.finrank_range_add_finrank_ker
    rw [r,Module.finrank_fin_fun] at h
    omega
  have eq:T.eval.range=evenSeven.range:=by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x,rfl⟩
      rw [evenSeven_range,LinearMap.mem_ker]
      change dot (T.eval x) (1:Word 7)=0
      have z:(wt (T.eval x):F)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr (par x)
      simpa only [wt,norm_eq_sum,Nat.cast_sum,dot,Pi.one_apply,mul_one,ZMod.natCast_zmod_val] using z
    · rw [r,LinearMap.finrank_range_of_inj evenSeven_inj,Module.finrank_fin_fun]
  let G:=LinearEquiv.ofInjective T.eval inj
  let E:Word 6≃ₗ[F] Word 6:=(LinearEquiv.ofInjective evenSeven evenSeven_inj).trans
    ((LinearEquiv.ofEq _ _ eq.symm).trans G.symm)
  refine ⟨⟨E,fun x=>?_⟩⟩
  change (G (G.symm ((LinearEquiv.ofEq _ _ eq.symm)
    ((LinearEquiv.ofInjective evenSeven evenSeven_inj) x)))).val=_
  rw [G.apply_symm_apply]
  rfl

def ep (x y:Word 6):F:=dot (evenSeven x) (evenSeven y)
def epLin : DualPair (Word 6):=evenPolar

theorem ep_law (x y:Word 6):epLin x y=ep x y:=dot_comm _ _
theorem ep_sym (a b:Word 6):ep a b=ep b a:=dot_comm _ _
theorem ep_add (a b x:Word 6):ep (a+b) x=ep a x+ep b x:=by rw [ep,map_add,dot_add_left]; rfl
theorem ep_zero : ∀ a:Word 6,ep a a=0:=by decide +kernel

theorem ep_dual_surj:Function.Surjective epLin :=by
  intro l
  have f:∀ e:Word 6,∃ a:Word 6,∀ i:Fin 6,ep a (unit 6 i)=e i:=by decide +kernel
  obtain ⟨a,h⟩:=f (fun i=>l (unit 6 i))
  refine ⟨a,LinearMap.ext (fun x=>?_ )⟩
  conv_lhs => rw [←decompose x]
  conv_rhs => rw [←decompose x]
  simp only [map_sum,map_smul,ep_law,h]

theorem checks_for_four (L:Submodule F (Word 6)) (dim:Module.finrank F L=4):
    ∃ u v:Word 6,u≠0 ∧ v≠0 ∧ u≠v ∧
      (∀ x:Word 6,x∈L↔ep u x=0 ∧ ep v x=0) :=by
  have t:=L.finrank_quotient_add_finrank
  rw [Module.finrank_fin_fun,dim] at t
  let J:(Word 6 ⧸ L)≃ₗ[F] F×F:=LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod,Module.finrank_self]; omega)
  let Q:=J.toLinearMap.comp L.mkQ
  obtain ⟨u,hu⟩:=ep_dual_surj ((LinearMap.fst F F F).comp Q)
  obtain ⟨v,hv⟩:=ep_dual_surj ((LinearMap.snd F F F).comp Q)
  have eq (x:Word 6):Q x=(ep u x,ep v x):=Prod.ext
    ((DFunLike.congr_fun hu x).symm.trans (ep_law _ _)) ((DFunLike.congr_fun hv x).symm.trans (ep_law _ _))
  have sur:Function.Surjective Q:=J.surjective.comp (Submodule.mkQ_surjective L)
  obtain ⟨r,hr⟩:=sur (1,0)
  obtain ⟨s,hs⟩:=sur (0,1)
  rw [eq] at hr hs
  have x:ep u r=1:=congrArg Prod.fst hr
  have y:ep v r=0:=congrArg Prod.snd hr
  have z:ep v s=1:=congrArg Prod.snd hs
  have zero:∀ a:Word 6,ep 0 a=0:=by decide +kernel
  refine ⟨u,v,fun h=>?_,fun h=>?_,fun h=>?_,fun x=>?_⟩
  · rw [h,zero] at x
    exact (zero_ne_one : (0:F)≠1) x
  · rw [h,zero] at z
    exact (zero_ne_one : (0:F)≠1) z
  · rw [h,y] at x
    exact (zero_ne_one : (0:F)≠1) x
  · have q:x∈L↔Q x=0:=by
      change _↔J (L.mkQ x)=0
      rw [J.map_eq_zero_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    rw [q,eq]
    exact Prod.mk_eq_zero

def twist (u v x:Word 6):F:=if ep u x=0 ∧ ep v x=0 then 0 else 1

theorem twist_add (u v a b:Word 6):
    twist u v (a+b)=twist u v a+twist u v b+ep u a*ep v b+ep v a*ep u b:=by
  have right (z x y:Word 6):ep z (x+y)=ep z x+ep z y:=by
    rw [ep_sym z (x+y),ep_add,ep_sym x z,ep_sym y z]
  simp only [twist,right]
  exact (by decide : ∀ a b c d:F,(if a+b=0 ∧ c+d=0 then (0:F) else 1)=
    (if a=0 ∧ c=0 then 0 else 1)+(if b=0 ∧ d=0 then 0 else 1)+a*d+c*b) _ _ _ _

theorem isotropic_check {C:BinaryCode 57} {D:Chart C 6 2} (e:Word 6≃ₗ[F] Word 6)
    (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (u v:Word 6) (un:u≠0) (q:∀ x,D.qBase (e x)=paritySeven x+twist u v x):
    ep u v=0:=by
  apply (Binary60.Low.bitCases _).resolve_right
  intro b
  have h (x:Word 6):D.quotientPair (e u) (e x)=0:=by
    have k:=q (u+x)
    rw [map_add,D.base_add_symm ev,q u,q x,paritySeven_add,show evenPolar u x=ep u x from ep_law u x,twist_add,
      ep_zero,ep_sym v u,b,zero_mul,add_zero,one_mul] at k
    have s:ep u x+ep u x=0:=CharTwo.add_self_eq_zero _
    linear_combination k+s
  have baz:D.quotientPair (e u)=0:=by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩:=e.surjective x
    exact h x
  exact un (e.map_eq_zero_iff.mp (D.quotientPair_inj hr (baz.trans (map_zero _).symm)))

end Binary57.NineAux24
