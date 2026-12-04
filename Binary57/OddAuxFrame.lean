import Binary57.OddAuxChart
import Binary57.NineAux28Frame

namespace Binary57.EightOdd.ModelInput
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic NineQuotient28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2520000

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 8}
  {L:Submodule F (Word 6)} (H:ModelInput T L) (Q:L→F)

theorem value_inj : Function.Injective H.value:=by
  intro x y e
  obtain ⟨a,ha⟩:=H.E.surjective x.val
  obtain ⟨b,hb⟩:=H.E.surjective y.val
  have t:H.value x=blockEmbed a:=by
    change Binary57.Cost.permute H.perm (T.eval x.val)=_
    rw [←ha,H.eval]
  have u:H.value y=blockEmbed b:=by
    change Binary57.Cost.permute H.perm (T.eval y.val)=_
    rw [←hb,H.eval]
  rw [t,u] at e
  exact Subtype.ext (ha.symm.trans ((congrArg H.E (blockEmbed_inj e)).trans hb))

noncomputable def singularFrame : Finset (Word 8):=
  ((Finset.univ:Finset L).filter (fun x=>x≠0∧Q x=0)).image H.value

theorem singular_frame_mem (x:L):H.value x∈H.singularFrame Q↔x≠0∧Q x=0:=by
  unfold singularFrame
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y,k,e⟩
    rw [H.value_inj e] at k
    exact (Finset.mem_filter.mp k).2
  · intro h
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

structure FrameProperties (Γ:Finset (Word 8)) : Prop where
  size:Γ.card=5
  sum:∑ x∈Γ,x=0
  avoids:∀ x∈Γ,∀ y∈Γ,x≠y→x+y∉Γ
  nonzero:0∉Γ
  weight:∑ x∈Γ,(wt x:ℤ)=16
  incidence:∀ i:Fin 8,∑ x∈Γ,((x i).val:ℤ)=2

include H in
theorem frame_properties (dim:Module.finrank F L=4) (deg:degreeLE 2 Q) (qz:Q 0=0)
    (gauss:(∑ x:L,sign (Q x))= -4)
    (inc:∀ i:Fin 8,(∑ x:L,if Q x=0 then ((T.eval x.val i).val:ℤ) else 0)=2):
    FrameProperties (H.singularFrame Q):=by
  obtain ⟨E,form⟩:=auxiliary_quad4 Q deg qz dim true gauss
  let A:=H.value.comp E.toLinearMap
  have ai:Function.Injective A:=H.value_inj.comp E.injective
  let Γ:=H.singularFrame Q
  have same:Γ=ellipticFrame.image A:=by
    ext y
    change y∈H.singularFrame Q↔y∈ellipticFrame.image A
    unfold singularFrame
    rw [Finset.mem_image,Finset.mem_image]
    constructor
    · rintro ⟨x,k,rfl⟩
      obtain ⟨n,z⟩:=(Finset.mem_filter.mp k).2
      obtain ⟨v,rfl⟩:=E.surjective x
      exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,E.map_ne_zero_iff.mp n,(form v).symm.trans z⟩,rfl⟩
    · rintro ⟨v,k,rfl⟩
      obtain ⟨n,z⟩:=(Finset.mem_filter.mp k).2
      exact ⟨E v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,E.map_ne_zero_iff.mpr n,(form v).trans z⟩,rfl⟩
  have wtSum:∑ x∈Γ,(wt x:ℤ)=16:=by
    change (∑ x∈H.singularFrame Q,(wt x:ℤ))=16
    rw [singularFrame,Finset.sum_image H.value_inj.injOn]
    simp only [H.value_weight]
    exact D.aux24_elliptic_frame_weights T L Q qz inc
  change FrameProperties Γ
  refine ⟨?_,?_,?_,?_,wtSum,fun i=>?_⟩
  · rw [same,Finset.card_image_of_injective _ ai,elliptic_frame_card]
  · rw [same,Finset.sum_image ai.injOn,←map_sum,elliptic_frame_sum,map_zero]
  · intro x hx y hy ne xy
    rw [same] at hx hy xy
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨c,hc,e⟩:=Finset.mem_image.mp xy
    have q : ∀ a b:Word 4,a≠0 → ell4 a=0 → b≠0 → ell4 b=0 → a≠b →
        ¬(a+b≠0 ∧ ell4 (a+b)=0):=by decide +kernel
    have n:=ai (e.trans (map_add A a b).symm)
    rw [n] at hc
    exact q a b (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp ha).2.2
      (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp hb).2.2
      (fun h=>ne (congrArg A h)) (Finset.mem_filter.mp hc).2
  · rw [same]
    intro z
    obtain ⟨v,vm,e⟩:=Finset.mem_image.mp z
    have t:=ai (e.trans A.map_zero.symm)
    exact (Finset.mem_filter.mp vm).2.1 t
  · change (∑ x∈H.singularFrame Q,((x i).val:ℤ))=2
    rw [singularFrame,Finset.sum_image H.value_inj.injOn,Finset.sum_filter]
    have e (x:L):(if x≠0∧Q x=0 then ((H.value x i).val:ℤ) else 0)=
        (if Q x=0 then ((T.eval x.val (H.perm i)).val:ℤ) else 0):=by
      by_cases z:x=0
      · subst x
        simp only [Submodule.coe_zero,map_zero,Pi.zero_apply,ZMod.val_zero,Nat.cast_zero,ite_self,qz,not_true_eq_false,false_and,ite_false]
      · simp only [z,ne_eq,not_false_eq_true,true_and]
        rfl
    exact (Finset.sum_congr rfl (fun x _=>e x)).trans (inc _)

end Binary57.EightOdd.ModelInput
