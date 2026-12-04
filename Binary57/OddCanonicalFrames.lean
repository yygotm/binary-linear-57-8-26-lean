import Binary57.OddAuxRepresentation
import Binary57.OddAuxFrameTwos

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2450000

theorem ModelInput.FrameProperties.permute {Γ:Finset (Word 8)}
    (F:ModelInput.FrameProperties Γ) (p:Equiv.Perm (Fin 8)):
    ModelInput.FrameProperties (Γ.image (Binary57.Cost.permute p)):=by
  let P := Binary57.Cost.permute p
  refine ⟨?_,?_,?_,?_,?_,fun i=>?_⟩
  · rw [Finset.card_image_of_injective _ P.injective,F.size]
  · rw [Finset.sum_image P.injective.injOn,←map_sum,F.sum,map_zero]
  · intro x hx y hy n m
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨c,hc,e⟩:=Finset.mem_image.mp m
    have c':c=a+b:=P.injective (e.trans (map_add P a b).symm)
    exact F.avoids a ha b hb (fun r=>n (congrArg P r)) (c' ▸ hc)
  · intro h
    obtain ⟨x,xh,e⟩:=Finset.mem_image.mp h
    have z:x=0:=P.map_eq_zero_iff.mp e
    exact F.nonzero (z ▸ xh)
  · rw [Finset.sum_image P.injective.injOn]
    change (∑ x ∈ Γ, (wt (Binary57.Cost.permute p x):ℤ))=16
    simp only [permute_weight,F.weight]
  · rw [Finset.sum_image P.injective.injOn]
    exact F.incidence (p i)

namespace CanonicalInput
variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 8}
  {L:Submodule F (Word 6)} {a b:Word 8} (K:CanonicalInput T L a b) (Q:L→F)

noncomputable def gamma : Finset (Word 8):=
  ((Finset.univ:Finset L).filter (fun x=>x≠0∧Q x=0)).image K.value

theorem gamma_iff (x:L):K.value x∈K.gamma Q↔x≠0∧Q x=0:=by
  unfold gamma
  constructor
  · intro m
    obtain ⟨y,n,e⟩:=Finset.mem_image.mp m
    rw [K.value_inj e] at n
    exact (Finset.mem_filter.mp n).2
  · intro n
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩,rfl⟩

theorem gamma_align (H:ModelInput T L) (p:Equiv.Perm (Fin 8))
    (h:∀ x:L,K.value x=Binary57.Cost.permute p (H.value x)):
    K.gamma Q=(H.singularFrame Q).image (Binary57.Cost.permute p):=by
  rw [gamma,ModelInput.singularFrame,Finset.image_image]
  exact Finset.image_congr (fun x _=>h x)

theorem gamma_relabel {u v:Word 8} (J:CanonicalInput T L u v) (p:Equiv.Perm (Fin 8))
    (h:∀ x:L,J.value x=Binary57.Cost.permute p (K.value x)):
    J.gamma Q=(K.gamma Q).image (Binary57.Cost.permute p):=by
  rw [gamma,gamma,Finset.image_image]
  exact Finset.image_congr (fun x _=>h x)

theorem gamma_origin (h0:Q 0=0) (x:L):
    Q x=1↔(K.value x∈insert 0 (K.gamma Q)↔false=true):=by
  have z:K.value x=0↔x=0:=⟨fun r=>K.value_inj (r.trans K.value.map_zero.symm),fun r=>by rw [r,map_zero]⟩
  rw [Finset.mem_insert,z,K.gamma_iff Q]
  have eq:x=0∨x≠0∧Q x=0↔Q x=0:=by
    by_cases h:x=0
    · subst x
      simp only [h0,eq_self,true_or]
    · simp only [h,ne_eq,not_false_eq_true,true_and,false_or]
  rw [eq]
  exact (by decide : ∀ a:F,a=1↔(a=0↔false=true)) _

end CanonicalInput
end Binary57.EightOdd
