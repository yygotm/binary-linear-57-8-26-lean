import Binary57.TenNormalForm
import Binary57.TenWalshTransport
namespace Binary57.TenComplement.Split
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic Chart
open LocalPrices.ThirteenTranslated
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1850000

def bitCoordinate : Fin 3→Word 2→ₗ[F] F
  | ⟨0,_⟩=>(LinearMap.proj 0:Word 2→ₗ[F] F)
  | ⟨1,_⟩=>(LinearMap.proj 1:Word 2→ₗ[F] F)
  | ⟨2,_⟩=>(LinearMap.proj 0:Word 2→ₗ[F] F)+(LinearMap.proj 1:Word 2→ₗ[F] F)

theorem coord_encode (y:Triple) (j k:Fin 3):
    encode y (Sum.inr (j,k))=bitCoordinate k (y j) := by fin_cases k <;> rfl

theorem dot_unit_rule (x:Word 6) (i:Fin 6):dot x (unit 6 i)=x i:=by
  simp [dot,unit,Pi.single_apply]

theorem functional_two (l:Word 2→ₗ[F] F):
    ∃ u:Word 2,∀ v,dot u v=l v := by
  let e:=unit 2
  refine ⟨![l (e 0),l (e 1)],fun v=>?_⟩
  have a:∀ v:Word 2,v=v 0 • unit 2 0+v 1 • unit 2 1:=by decide +kernel
  conv_rhs => rw [a v]
  rw [map_add,map_smul,map_smul,dot,Fin.sum_univ_two]
  change l (e 0)*v 0+l (e 1)*v 1=v 0*l (e 0)+v 1*l (e 1)
  ring

theorem half_count (t:ℕ) (hi:t≤3) (s:F):
    (((if s=0 then 2*t else 10-2*t)/2:ℕ):F)=(t:F)+s := by
  exact (by decide +kernel : ∀ x:Fin 4,∀ b:F,
    (((if b=0 then 2*x.val else 10-2*x.val)/2:ℕ):F)=(x.val:F)+b) ⟨t,by omega⟩ s

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem normalized_eval (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (T:ExcessEvaluation D 10)
    (inj:Function.Injective T.eval) (cap:∀ x,wt (T.eval x)≤8) (even:∀ x,2∣wt (T.eval x))
    (sing:∀ x,wt (T.eval x)=2 ∨ wt (T.eval x)=8→D.qBase x=0)
    (Q:Word 6→F) (eq:∀ x,((wt (T.eval x)/2:ℕ):F)=D.qBase x+Q x) :
    ∃ (S:Word 6≃ₗ[F] Word 6) (center:Fin 10),
      (∀ x,Q (S x)=split J J K (read x)+(countBlocks (read x):F)+D.quotientPair (T.point center) (S x)) ∧
      (∀ z,z∈pointsE ↔ z∈Finset.univ.image
        (fun j:Fin 10=>transport D hr S (T.point j+T.point center))) := by
  obtain ⟨L,l,f,i,k,par,at1,at3⟩:=ten_labels C D hk ev br hr T.eval inj cap even sing
  obtain ⟨O⟩:=ordering L l par f i at1 at3
  have ker (x:Word 6):L (T.eval x)=0:=by
    apply LinearMap.mem_ker.mp
    rw [k]
    exact ⟨(x,0),by simp [addOne_apply]⟩
  let P:=LinearEquiv.ofBijective (O.centered T.eval) (O.centered_bijective T.eval ker inj cap)
  have dec : ∀ (j:Fin 3) (v:Word 2),v≠0→countBlocks (component j v)=1:=by decide +kernel
  have zero:∀ (j:Fin 3) (v:Word 2),D.qBase (P.symm (component j v))=0:=by
    intro j v
    by_cases o:v=0
    · subst v
      have z:component j (0:Word 2)=0:=by funext i k; by_cases h:i=j <;> simp [component,h]
      rw [z,map_zero]
      simp [qBase,halfBit]
    · have h:=O.centered_weight T.eval ker (P.symm (component j v))
      change wt (T.eval (P.symm (component j v)))=
        if O.theta T.eval _=0 then 2*countBlocks (P (P.symm (component j v)))
          else 10-2*countBlocks (P (P.symm (component j v))) at h
      rw [P.apply_symm_apply,dec _ _ o] at h
      apply sing
      rw [h]
      split <;> decide
  obtain ⟨U,shape,size,parts⟩:=ten_split D hk ev br P zero
  let S:=readLinear.trans U
  let z (j:Fin 10):Word 6:=transport D hr S (T.point j+T.point O.center)
  have value (j:Fin 10) (x:Word 6):
      dot (z j) x=T.eval (S x) j+O.theta T.eval (S x) := by
    change dot (transport D hr S (T.point j+T.point O.center)) x=_
    rw [transport_apply,map_add,LinearMap.add_apply]
    rfl
  have centre (x:Word 6):O.theta T.eval (S x)=D.quotientPair (T.point O.center) (S x):=rfl
  refine ⟨S,O.center,fun x=>?_,fun w=>?_⟩
  · have p:=O.centered_weight T.eval ker (S x)
    change wt (T.eval (S x))=if O.theta T.eval (S x)=0 then 2*countBlocks (P (U (read x)))
      else 10-2*countBlocks (P (U (read x))) at p
    rw [size] at p
    have d:countBlocks (read x)≤3:=(Finset.card_le_card (Finset.subset_univ _)).trans_eq (by decide)
    have h:=eq (S x)
    change ((wt (T.eval (S x))/2:ℕ):F)=D.qBase (U (read x))+Q (S x) at h
    rw [p,half_count _ d,shape,centre] at h
    exact (by decide : ∀ a b c d:F,a+b=c+d→d=c+a+b) _ _ _ _ h
  · have inclusion : Finset.univ.image z ⊆ pointsE := by
      intro w hw
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hw
      obtain ⟨a,rfl⟩:=O.slot.surjective j
      cases a with
      | inl u =>
        cases u
        have zz:T.point O.center+T.point O.center=0:=by funext i; exact CharTwo.add_self_eq_zero _
        have r:z O.center=0:=by unfold z; rw [zz,map_zero]
        exact (support_model _).mpr (Or.inl r)
      | inr h =>
        obtain ⟨i,k⟩:=h
        obtain ⟨j,l,law⟩:=parts i (bitCoordinate k)
        obtain ⟨v,hv⟩:=functional_two l
        have row (x:Word 6):dot (z (O.slot (Sum.inr (i,k)))) x=dot v (read x j) := by
          rw [value,O.reorder T.eval ker,coord_encode,add_assoc,CharTwo.add_self_eq_zero,add_zero]
          change bitCoordinate k (P (U (read x)) i)=_
          rw [law,hv]
        by_cases h:v=0
        · apply (support_model _).mpr
          left
          funext i
          have rr:=row (unit 6 i)
          rw [h,dot_unit_rule] at rr
          simpa [dot] using rr
        · exact (support_model _).mpr (Or.inr ⟨j,v,h,row⟩)
    have unique:Function.Injective z:=by
      intro a b e
      apply T.inj
      exact add_right_cancel ((transport D hr S).injective e)
    have sizes:(Finset.univ.image z).card=10:=by
      rw [Finset.card_image_of_injective _ unique,Finset.card_univ,Fintype.card_fin]
    have all:=Finset.eq_of_subset_of_card_le inclusion (by rw [sizes,points.2.1])
    change w∈pointsE ↔ w∈Finset.univ.image z
    rw [all]

end Binary57.TenComplement.Split
