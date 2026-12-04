import Binary57.AuxiliaryTwentyEight
import Binary57.IsotropicSplit
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary60.Low (addDeg constDeg)
open scoped BigOperators Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
variable {C:BinaryCode 57} (D:Chart C 6 2)

def phaseVector : Word 6→ₗ[F] Word 6 :=
  LinearMap.pi (fun i=>LinearMap.flip D.quotientPair (Isotropic.unit 6 i))

theorem phaseVector_rule (p x:Word 6):dot x (D.phaseVector p)=D.quotientPair p x := by
  conv_rhs => rw [←Isotropic.decompose x]
  simp only [dot,map_sum,map_smul,smul_eq_mul]
  rfl

noncomputable def phaseVectorEquiv (hr:Module.finrank F (radical C)=2) : Word 6≃ₗ[F] Word 6 := by
  have inj:Function.Injective D.phaseVector:=by
    intro a b e
    apply D.quotientPair_inj hr
    apply LinearMap.ext; intro x
    rw [←D.phaseVector_rule,←D.phaseVector_rule,e]
  exact LinearEquiv.ofBijective D.phaseVector ⟨inj,Finite.surjective_of_injective inj⟩

 

theorem rank_four_walsh_degree (hr:Module.finrank F (radical C)=2) (g:Word 6→F) (dg:degreeLE 2 g)
    (mg:mass g=24) :
    ∃ (L:Submodule F (Word 6)) (Q:L→F),
      Module.finrank F L=4 ∧ Q 0=0 ∧ degreeLE 2 Q ∧
      (∀ u:L,D.FT (fun x=>sign (g x)) u.val=16*sign (Q u)) ∧
      (∀ u∉L,D.FT (fun x=>sign (g x)) u=0) := by
  let W:=D.FT (fun x=>sign (g x))
  let A:=CodeArithmetic.polarMap dg
  let E:=D.phaseVectorEquiv hr
  let L:=A.range.comap E.toLinearMap
  let e : L≃ₗ[F] A.range := {
    toFun := fun u=>⟨E u.val,u.property⟩
    invFun := fun u=>⟨E.symm u.val,by change E (E.symm u.val)∈A.range; rw [E.apply_symm_apply]; exact u.property⟩
    left_inv := fun _=>Subtype.ext (E.symm_apply_apply _)
    right_inv := fun _=>Subtype.ext (E.apply_symm_apply _)
    map_add' := fun a b=>Subtype.ext (E.map_add a.val b.val)
    map_smul' := fun t a=>Subtype.ext (E.map_smul t a.val) }
  have er (u:L):(e u).val=D.phaseVector u.val:=rfl
  have p:=hasPolar_of_degree dg
  have gauss:(∑ x,sign (g x))=16:=by
    have sig:=signed_weight g
    have t:(∑ x,((g x).val:ℤ))=(mass g:ℤ):=(Nat.cast_sum _ _).symm
    rw [t,mg] at sig
    exact sig
  have sq:=gauss_squared p
  rw [gauss] at sq
  have eq:(2:ℤ)^(12-Module.finrank F A.range)=256:=(sq.resolve_left (by decide)).symm
  have ub:Module.finrank F A.range≤6:=by
    have h:=Submodule.finrank_le A.range
    rwa [Module.finrank_fin_fun] at h
  have rk:Module.finrank F A.range=4:=by
    let r:=Module.finrank F A.range
    have test (r:ℕ) (le:r≤6) (e:(2:ℤ)^(12-r)=256):r=4:=by
      interval_cases r <;> first | decide | norm_num at e
    exact test r ub eq
  have lr:Module.finrank F L=4:=e.finrank_eq.trans rk
  obtain ⟨j,jr⟩:=A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let T:=j.comp e.toLinearMap
  have QR (u:L):A (T u)=D.phaseVector u.val:=by
    have h:=DFunLike.congr_fun jr (e u)
    change A.rangeRestrict (j (e u))=e u at h
    exact (congrArg Subtype.val h).trans (er u)
  let Q (u:L):F:=g (T u)+g 0
  have Q0:Q 0=0:=by
    change g (T 0)+g 0=0
    rw [map_zero,CharTwo.add_self_eq_zero]
  have law (u:L):W u.val=16*sign (Q u):=by
    have h (x:Word 6):sign (g x)*D.pk u.val x=sign (g (x+T u))*sign (Q u):=by
      have e: g (x+T u)+Q u=g x+D.quotientPair u.val x:=by
        unfold Q
        rw [p,QR,D.phaseVector_rule]
        abel_nf
        have a:=CharTwo.add_self_eq_zero (g (T u))
        have b:=CharTwo.add_self_eq_zero (g 0)
        linear_combination a+b
      rw [pk,←sign_add,←sign_add,e]
    unfold W FT
    simp only [h,←Finset.sum_mul]
    rw [show (∑ x:Word 6,sign (g (x+T u)))=∑ x:Word 6,sign (g x) from
      Equiv.sum_comp (Equiv.addRight (T u)) (fun x=>sign (g x)),gauss]
  have norm:(∑ x:Word 6,(W x)^2)=4096:=D.sign_energy hr g
  let S:Finset (Word 6):=Finset.univ.filter (fun x:Word 6=>x∈L)
  have c:S.card=16:=by
    rw [←Fintype.card_subtype]
    change Fintype.card L=16
    rw [Module.card_eq_pow_finrank (K:=F),lr]; decide
  have row (x:Word 6) (m:x∈S):(W x)^2=256:=by
    let a:L:=⟨x,(Finset.mem_filter.mp m).2⟩
    have h:=law a
    change W x=16*sign (Q a) at h
    rw [h,pow_two]
    have q:=sign_sq (Q a)
    linear_combination 256*q
  have sum:(∑ x∈S,(W x)^2)=4096:=by
    rw [Finset.sum_congr rfl row,Finset.sum_const,nsmul_eq_mul,c]; decide
  have other:(∑ x∈Finset.univ \ S,(W x)^2)=0:=by
    have t:=Finset.sum_sdiff (f:=fun x:Word 6=>(W x)^2) (Finset.subset_univ S)
    rw [sum,norm] at t
    omega
  have dQ:degreeLE 2 Q:=addDeg 2
    (degree_precomp (G:=L) (H:=Word 6) 2 T.toAddMonoidHom g dg)
    (constDeg 2 (g 0))
  refine ⟨L,Q,lr,Q0,dQ,law,fun u nu=>?_⟩
  have z: u∈Finset.univ \ S:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simpa [S]⟩
  have eq: (W u)^2=0:=(Finset.sum_eq_zero_iff_of_nonneg (fun x _=>sq_nonneg (W x))).mp other _ z
  rw [pow_two] at eq
  exact mul_self_eq_zero.mp eq
theorem rank_four_walsh (hr:Module.finrank F (radical C)=2) (g:Word 6→F) (dg:degreeLE 2 g)
    (mg:mass g=24) :
    ∃ (L:Submodule F (Word 6)) (Q:L→F),
      Module.finrank F L=4 ∧ Q 0=0 ∧
      (∀ u:L,D.FT (fun x=>sign (g x)) u.val=16*sign (Q u)) ∧
      (∀ u∉L,D.FT (fun x=>sign (g x)) u=0) := by
  obtain ⟨L,Q,dim,z,_,inside,outside⟩:=D.rank_four_walsh_degree hr g dg mg
  exact ⟨L,Q,dim,z,inside,outside⟩

end Binary57.Chart
