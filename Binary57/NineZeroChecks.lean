import Binary57.NineZeroEval
namespace Binary57.NineZero
open Binary58 BinaryBasics CodeArithmetic Isotropic
open scoped Classical BigOperators
set_option maxHeartbeats 1700000

 
theorem parity_section {V:Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (dim:Module.finrank F V=3) (p:V→ₗ[F] F) (a:V) (one:p a=1):
    ∃ E:V≃ₗ[F] F×Word 2,∀ x,(E x).1=p x := by
  have nz:p≠0:=fun e=>one_ne_zero (one.symm.trans (DFunLike.congr_fun e a))
  have kdim:=Module.Dual.finrank_ker_add_one_of_ne_zero nz
  rw [dim] at kdim
  let K:=p.ker
  let E:K≃ₗ[F] Word 2:=LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun]
    change Module.finrank F p.ker=2
    omega)
  let L:F→ₗ[F] V := (LinearMap.id : F→ₗ[F] F).smulRight a
  have pl (t:F):p (L t)=t:=by
    change p (t • a)=t
    rw [map_smul,one,smul_eq_mul,mul_one]
  let R:=LinearMap.id-L.comp p
  have r0 (x:V):p (R x)=0:=by
    change p (x-L (p x))=0
    rw [map_sub,pl,sub_self]
  let T:V→ₗ[F] K:=R.codRestrict K (fun x=>r0 x)
  let W:=LinearMap.prod p (E.toLinearMap.comp T)
  have wl (x:V):W x=(p x,E (T x)):=rfl
  have inj:Function.Injective W:=by
    intro x y e
    have z:p x=p y:=congrArg Prod.fst e
    have h:T x=T y:=E.injective (congrArg Prod.snd e)
    have r: x-L (p x)=y-L (p y):=congrArg Subtype.val h
    rw [z] at r
    have e:=congrArg (fun a:V=>a+L (p y)) r
    simpa only [sub_add_cancel] using e
  have sur:Function.Surjective W:=by
    intro ⟨t,y⟩
    let k:=E.symm y
    let x:=L t+k.val
    have u:p x=t:=by
      unfold x
      rw [map_add,pl,show p k.val=0 from k.property,add_zero]
    refine ⟨x,Prod.ext u ?_⟩
    change E (T x)=y
    rw [←E.apply_symm_apply y]
    apply congrArg E
    apply Subtype.ext
    change x-L (p x)=k.val
    rw [u]
    unfold x
    abel
  exact ⟨LinearEquiv.ofBijective W ⟨inj,sur⟩,fun _=>rfl⟩

theorem labels_for_nine {C:BinaryCode 57} (D:Chart C 6 2) (m:D.nConst=9)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (zero:D.markSum=0) :
    ∃ (P:Word 9→ₗ[F] F×Word 2) (labels:Fin 9→Word 2),
      Function.Surjective P ∧ P.ker=(D.siteEval m).range ∧
      (∀ j,P (unit 9 j)=(1,labels j)) ∧
      (∀ x,P x=((∑ j,x j),(∑ j,x j • labels j))) := by
  let R:=(D.siteEval m).range
  let par:Word 9→ₗ[F] F:=Binary60.dotLin (fun _=>1)
  have pd (x:Word 9):par x=∑ j,x j:=by simp [par,Binary60.dotLin,dot]
  have van (x:Word 9) (hx:x∈R):par x=0:=by
    obtain ⟨y,rfl⟩:=hx
    have e:((wt (D.siteEval m y):ℕ):F)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr (D.mark_sum_even m hr zero y)
    rw [pd]
    simpa only [wt,norm_eq_sum,Nat.cast_sum,ZMod.natCast_zmod_val] using e
  let p:=R.liftQ par van
  let a:=R.mkQ (unit 9 0)
  have one:p a=1:=by change par (unit 9 0)=1; decide
  have dimR:Module.finrank F R=6:=by
    have h:=D.site_injective m (by decide) hk hd ev (by omega : delta C≠128)
    rw [LinearMap.finrank_range_of_inj h,Module.finrank_fin_fun]
  have dimQ:=R.finrank_quotient_add_finrank
  rw [dimR,Module.finrank_fin_fun] at dimQ
  obtain ⟨E,hE⟩:=parity_section (show Module.finrank F (Word 9 ⧸ R)=3 by omega) p a one
  let P:=E.toLinearMap.comp R.mkQ
  let l (j:Fin 9):Word 2:=(P (unit 9 j)).2
  have units (j:Fin 9):P (unit 9 j)=(1,l j):=by
    refine Prod.ext ?_ rfl
    change (E (R.mkQ (unit 9 j))).1=1
    rw [hE]
    change par (unit 9 j)=1
    rw [pd]
    exact (by decide : ∀ j:Fin 9,(∑ i:Fin 9,unit 9 j i)=1) j
  refine ⟨P,l,E.surjective.comp R.mkQ_surjective,?_,units,fun x=>?_⟩
  · ext x
    change E (R.mkQ x)=0 ↔ x∈R
    rw [E.map_eq_zero_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  · conv_lhs => rw [←decompose x]
    simp only [map_sum,map_smul,units,Prod.smul_mk,smul_eq_mul,mul_one]
    exact Prod.ext Prod.fst_sum Prod.snd_sum

end Binary57.NineZero
