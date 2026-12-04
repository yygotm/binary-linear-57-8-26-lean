import Binary57.SevenMaxCheck
namespace Binary57.Chart.SevenEval
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

def mask (l:ℕ) (i:Fin 7):F:=if i.val<l-1 ∨ i=Fin.last 6 then 1 else 0
def code (l:ℕ):Word 6→ₗ[F] Word 7 where
  toFun x := Fin.snoc x (∑ i:Fin 6,if i.val<l-1 then x i else 0)
  map_add' x y := by
    funext i; refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [Fin.snoc_last,Pi.add_apply]
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _=>by split <;> simp)
    · simp [Pi.add_apply]
  map_smul' a x := by
    funext i; refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [Fin.snoc_last,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
      exact Finset.sum_congr rfl (fun j _=>by split <;> simp)
    · simp [Pi.smul_apply]

@[simp] theorem code_front (l:ℕ) (x:Word 6) (i:Fin 6):code l x i.castSucc=x i:=by simp [code]
@[simp] theorem code_last (l:ℕ) (x:Word 6):code l x (Fin.last 6)=∑ i:Fin 6,if i.val<l-1 then x i else 0:=by
  change Fin.snoc (α:=fun _ : Fin 7=>F) x (∑ i:Fin 6,if i.val<l-1 then x i else 0) (Fin.last 6)=_
  rw [Fin.snoc_last]

theorem code_inj (l:ℕ):Function.Injective (code l):=by
  intro x y h; funext i
  simpa only [code_front] using congrFun h i.castSucc

theorem code_range (l:ℕ) : (code l).range=(Binary60.dotLin (mask l)).ker := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro x ⟨y,rfl⟩
    change dot (code l y) (mask l)=0
    rw [dot,Fin.sum_univ_castSucc,code_last]
    have a (i:Fin 6):code l y i.castSucc*mask l i.castSucc=(if i.val<l-1 then y i else 0):=by
      simp only [code_front,mask,Fin.val_castSucc,Fin.castSucc_ne_last,or_false,mul_ite,mul_one,mul_zero]
    have b:mask l (Fin.last 6)=1:=by unfold mask; rw [if_pos (Or.inr rfl)]
    simp only [a,b,mul_one]
    exact CharTwo.add_self_eq_zero _
  · rw [LinearMap.finrank_range_of_inj (code_inj l),Module.finrank_fin_fun]
    have nz : Binary60.dotLin (mask l)≠0:=by
      intro z; have h:=DFunLike.congr_fun z (Isotropic.unit 7 (Fin.last 6))
      change dot (Isotropic.unit 7 (Fin.last 6)) (mask l)=0 at h
      have axis (i:Fin 7) (v:Word 7):dot (Isotropic.unit 7 i) v=v i:=by
        rw [dot_comm]; simp [dot,Isotropic.unit,Pi.single_apply,mul_ite]
      rw [axis] at h
      unfold mask at h
      rw [if_pos (Or.inr rfl)] at h
      exact one_ne_zero h
    have h:=Module.Dual.finrank_ker_add_one_of_ne_zero nz
    rw [Module.finrank_fin_fun] at h
    omega

def perm (e:Equiv.Perm (Fin 7)) : Word 7≃ₗ[F] Word 7 where
  toFun x i := x (e i)
  invFun x i := x (e.symm i)
  left_inv x := funext (fun i=>congrArg x (e.apply_symm_apply i))
  right_inv x := funext (fun i=>congrArg x (e.symm_apply_apply i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem wt_perm (e:Equiv.Perm (Fin 7)) (x:Word 7) : wt (perm e x)=wt x := by
  simp only [wt,norm_eq_sum]
  exact Equiv.sum_comp e (fun i=>(x i).val)

theorem dot_perm (e:Equiv.Perm (Fin 7)) (x y:Word 7): dot (perm e x) (perm e y)=dot x y :=
  Equiv.sum_comp e (fun i=>x i*y i)

private theorem weight_support (w:Word 7):Fintype.card {i:Fin 7 // w i=1}=wt w :=by
  rw [Fintype.card_subtype,wt,norm_eq_sum]
  simp only [Finset.card_filter]
  exact Finset.sum_congr rfl (fun i _=>(by decide : ∀ b:F,(if b=1 then 1 else 0)=b.val) _)

theorem match_mask (w h:Word 7) (eq:wt w=wt h) : ∃ e:Equiv.Perm (Fin 7),perm e w=h := by
  let p (i:Fin 7):Prop:=h i=1
  let q (i:Fin 7):Prop:=w i=1
  have hp:Fintype.card {i // p i}=Fintype.card {i // q i}:=(weight_support h).trans (eq.symm.trans (weight_support w).symm)
  have hn:Fintype.card {i // ¬p i}=Fintype.card {i // ¬q i}:=by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,hp]
  let ep:=Fintype.equivOfCardEq hp
  let en:=Fintype.equivOfCardEq hn
  let e:=Equiv.subtypeCongr ep en
  refine ⟨e,funext fun i=>?_⟩
  change w (e i)=h i
  rcases Binary60.Low.bitCases (h i) with b|b
  · have notp : ¬p i := by unfold p; rw [b]; exact zero_ne_one
    have ee:e i=(en ⟨i,notp⟩).val:=by simp [e,Equiv.subtypeCongr,notp]
    have t:(w (e i))≠1:=ee ▸ (en ⟨i,notp⟩).property
    exact ((Binary60.Low.bitCases _).resolve_right t).trans b.symm
  · have yes:p i:=b
    have ee:e i=(ep ⟨i,yes⟩).val:=by simp [e,Equiv.subtypeCongr,yes]
    exact (congrArg w ee).trans ((ep ⟨i,yes⟩).property.trans b.symm)

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem site_model (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) (m:D.nConst=7)
    (w:Word 7) (ell:wt w≤7) (ran:(D.siteEval m).range=(Binary60.dotLin w).ker) :
    ∃ (e:Equiv.Perm (Fin 7)) (J:Word 6≃ₗ[F] Word 6),
      ∀ x,perm e (D.siteEval m (J x))=code (wt w) x := by
  let l:=wt w
  have pwt : ∀ j:Fin 8,0<j.val→wt (mask j.val)=j.val := by decide +kernel
  have wne:w≠0:=by
    intro z
    have eq:=LinearMap.finrank_range_of_inj (D.site_injective m (by decide) hk hd ev ub)
    rw [Module.finrank_fin_fun,ran,z] at eq
    have dt:Binary60.dotLin (0:Word 7)=0:=by
      apply LinearMap.ext; intro x; change dot x 0=0; simp [dot]
    rw [dt,LinearMap.ker_zero,finrank_top,Module.finrank_fin_fun] at eq
    omega
  have pos:0<l:=by
    by_contra! h
    have zw:wt w=0:=Nat.eq_zero_of_le_zero h
    exact wne (hammingNorm_eq_zero.mp zw)
  obtain ⟨e,q⟩:=match_mask w (mask l) (pwt ⟨l,by omega⟩ pos).symm
  let T:Word 6→ₗ[F] Word 7:=(perm e).toLinearMap.comp (D.siteEval m)
  have inj:Function.Injective T:=(perm e).injective.comp (D.site_injective m (by decide) hk hd ev ub)
  have range:T.range=(code l).range:=by
    rw [code_range]
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x,rfl⟩
      change dot (perm e (D.siteEval m x)) (mask l)=0
      rw [←q,dot_perm]
      have h:D.siteEval m x∈(D.siteEval m).range:=⟨x,rfl⟩
      rwa [ran,LinearMap.mem_ker] at h
    · rw [LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun,←code_range,
        LinearMap.finrank_range_of_inj (code_inj l),Module.finrank_fin_fun]
  let J:Word 6≃ₗ[F] Word 6:=(LinearEquiv.ofInjective (code l) (code_inj l)).trans
    ((LinearEquiv.ofEq _ _ range.symm).trans (LinearEquiv.ofInjective T inj).symm)
  refine ⟨e,J,fun x=>?_⟩
  change T (J x)=code l x
  have h:((LinearEquiv.ofInjective T inj) (J x)).val=code l x:=by dsimp [J]; simp
  exact h
end Binary57.Chart.SevenEval
