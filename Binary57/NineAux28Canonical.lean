import Binary57.NineAux28Frame
import Binary57.FiveFrameRelabel
namespace Binary57.Chart.NineQuotient28
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic SevenEval
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

theorem E5_mem_even (x:Word 4):E5 x∈evenFive := by
  change dot (E5 x) (1:Word 5)=0
  simp only [dot,Pi.one_apply,mul_one,E5_sum]

noncomputable def padEven : Word 4≃ₗ[F] evenFive := by
  let L:Word 4→ₗ[F] evenFive:=E5.codRestrict evenFive E5_mem_even
  have inj:Function.Injective L:=fun x y h=>E5_inj (congrArg Subtype.val h)
  have dim:Module.finrank F L.range=Module.finrank F evenFive:=by
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun,even_five_dim]
  exact LinearEquiv.ofBijective L ⟨inj,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq dim)⟩

theorem padEven_val (w:Word 4):(padEven w).val=E5 w:=rfl

theorem rename_even (e:Equiv.Perm (Fin 5)) (x:evenFive):FiveFrame.rename e x.val∈evenFive:=by
  change dot (FiveFrame.rename e x.val) (1:Word 5)=0
  have h:dot x.val (1:Word 5)=0:=x.property
  simpa only [dot,Pi.one_apply,mul_one,FiveFrame.rename_eval] using
    (Equiv.sum_comp e.symm (fun i=>x.val i)).trans
      (show (∑ i:Fin 5,x.val i)=0 by simpa only [dot,Pi.one_apply,mul_one] using h)

noncomputable def permEven (e:Equiv.Perm (Fin 5)):evenFive≃ₗ[F] evenFive :=
  { ((FiveFrame.rename e).toLinearMap.comp evenFive.subtype).codRestrict evenFive (rename_even e) with
    invFun := fun x=>⟨FiveFrame.rename e.symm x.val,rename_even e.symm x⟩
    left_inv := by
      intro x
      apply Subtype.ext
      funext i
      change FiveFrame.rename e.symm (FiveFrame.rename e x.val) i=x.val i
      rw [FiveFrame.rename_eval,FiveFrame.rename_eval,Equiv.symm_symm,e.symm_apply_apply]
    right_inv := by
      intro x
      apply Subtype.ext
      funext i
      change FiveFrame.rename e (FiveFrame.rename e.symm x.val) i=x.val i
      rw [FiveFrame.rename_eval,FiveFrame.rename_eval,Equiv.symm_symm,e.apply_symm_apply] }

def normalQ (w:Word 4):F :=
  if w=0 ∨ E5 w∈FiveFrame.normalFrame then 0 else 1

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 5} (H:NineQuotient28 D T)

theorem canonical_quotient (E:Word 4≃ₗ[F] evenFive)
    (two:(ellipticFrame.filter (fun w=>wt (E w).val=4)).card=2) :
    ∃ (J:Word 4≃ₗ[F] Word 4) (e:Equiv.Perm (Fin 5)),
      (∀ w,(E (J w)).val=FiveFrame.rename e (E5 w)) ∧
      (∀ w,ell4 (J w)=normalQ w) := by
  let L (w:Word 4):Word 5:=(E w).val
  let S:=ellipticFrame.image L
  have inj:Function.Injective L:=fun a b h=>E.injective (Subtype.ext h)
  have sc:S.card=5:=(Finset.card_image_of_injective _ inj).trans elliptic_frame_card
  have ss:(∑ w∈S,w)=0:=by
    unfold S
    rw [Finset.sum_image inj.injOn]
    let B:Word 4→ₗ[F] Word 5:=evenFive.subtype.comp E.toLinearMap
    change (∑ w∈ellipticFrame,B w)=0
    rw [←map_sum,elliptic_frame_sum,map_zero]
  have ev (x:Word 5) (hx:x∈S):2∣wt x:=by
    obtain ⟨w,_,rfl⟩:=Finset.mem_image.mp hx
    exact (mem_evenFive _).mp (E w).property
  have nz (x:Word 5) (hx:x∈S):x≠0:=by
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
    have p:w≠0:=(Finset.mem_filter.mp hw).2.1
    intro ex
    apply p
    apply E.map_eq_zero_iff.mp
    exact Subtype.ext ex
  have two' : (S.filter (fun x=>wt x=4)).card=2:=by
    have e:(ellipticFrame.filter (fun w=>wt (E w).val=4)).image L=S.filter (fun x=>wt x=4):=by
      ext w
      simp only [S,Finset.mem_filter,Finset.mem_image]
      constructor
      · rintro ⟨x,⟨ex,wx⟩,rfl⟩
        exact ⟨⟨x,ex,rfl⟩,wx⟩
      · rintro ⟨⟨x,p,rfl⟩,q⟩
        exact ⟨x,⟨p,q⟩,rfl⟩
    rw [←e,Finset.card_image_of_injective _ inj,two]
  obtain ⟨e,normal⟩:=FiveFrame.normalize_frame S sc ss ev nz two'
  let J:=((padEven.trans (permEven e)).trans E.symm)
  have eval (w:Word 4):(E (J w)).val=FiveFrame.rename e (E5 w):=by
    change (E (E.symm (permEven e (padEven w)))).val=_
    rw [E.apply_symm_apply]
    rfl
  refine ⟨J,e,eval,?_⟩
  intro w
  have eq:ell4 (J w)=0↔w=0 ∨ E5 w∈FiveFrame.normalFrame:=by
    by_cases zero:w=0
    · subst w; rw [J.map_zero]; simp [ell4]
    · simp only [zero,false_or]
      have eJ:J w≠0:=J.map_ne_zero_iff.mpr zero
      have lk:ell4 (J w)=0↔J w∈ellipticFrame:=by simp [ellipticFrame,eJ]
      rw [lk]
      have en:J w∈ellipticFrame↔(E (J w)).val∈S:=by
        constructor
        · intro h; exact Finset.mem_image.mpr ⟨J w,h,rfl⟩
        · intro h; obtain ⟨z,hz,eq⟩:=Finset.mem_image.mp h
          exact inj eq ▸ hz
      rw [en,←normal,eval]
      constructor
      · intro h
        obtain ⟨z,mp,hz⟩:=Finset.mem_image.mp h
        exact (FiveFrame.rename e).injective hz ▸ mp
      · intro h
        exact Finset.mem_image.mpr ⟨E5 w,h,rfl⟩
  unfold normalQ
  rcases Binary60.Low.bitCases (ell4 (J w)) with a|b
  · rw [a,if_pos (eq.mp a)]
  · rw [b,if_neg (fun h=>one_ne_zero (b.symm.trans (eq.mpr h)))]

end Binary57.Chart.NineQuotient28
