import Binary57.IsotropicSplit
namespace Binary57.Isotropic
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1150000
variable {V:Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

 
noncomputable def splitNondeg {k:ℕ} (B:DualPair V) (U:Word k→ₗ[F] V)
    (inject:Function.Injective ((eval B U).comp U)) :
    (Word k×(eval B U).ker)≃ₗ[F] V :=
  let L:=LinearEquiv.ofBijective ((eval B U).comp U) ⟨inject,LinearMap.surjective_of_injective inject⟩
  let P:=L.symm.toLinearMap.comp (eval B U)
  have left (u:Word k):P (U u)=u:=L.symm_apply_apply u
  have zero (v:(eval B U).ker):P v.val=0:=by
    change L.symm (eval B U v.val)=0
    rw [show eval B U v.val=0 from v.property,map_zero]
  { toFun := fun v=>U v.1+v.2.val
    invFun := fun v=>(P v,⟨v-U (P v),by
      change eval B U (v-U (P v))=0
      rw [map_sub]
      change eval B U v-L (L.symm (eval B U v))=0
      rw [L.apply_symm_apply,sub_self]⟩)
    left_inv := by
      rintro ⟨u,v⟩; apply Prod.ext
      · change P (U u+v.val)=u; rw [map_add,left,zero,add_zero]
      · apply Subtype.ext
        change U u+v.val-U (P (U u+v.val))=v.val
        rw [map_add,left,zero,add_zero]; abel
    right_inv := fun v=>by dsimp only; abel
    map_add' := fun x y=>by
      change U (x.1+y.1)+(x.2.val+y.2.val)=_
      rw [map_add]; abel
    map_smul' := fun c x=>by
      change U (c • x.1)+c • x.2.val=c • (U x.1+x.2.val)
      rw [map_smul,smul_add] }

theorem splitNondeg_val {k:ℕ} (B:DualPair V) (U:Word k→ₗ[F] V)
    (inj:Function.Injective ((eval B U).comp U)) (x:Word k×(eval B U).ker):
    splitNondeg B U inj x=U x.1+x.2.val :=rfl

theorem split_dim {k:ℕ} (B:DualPair V) (U:Word k→ₗ[F] V)
    (inj:Function.Injective ((eval B U).comp U)) :
    k+Module.finrank F (eval B U).ker=Module.finrank F V := by
  have e:Module.finrank F (Word k×(eval B U).ker)=Module.finrank F V:=
    (splitNondeg B U inj).finrank_eq
  rwa [Module.finrank_prod,Module.finrank_fin_fun] at e

theorem gauss_product {k:ℕ} [Fintype V] (B:DualPair V) (U:Word k→ₗ[F] V)
    (inj:Function.Injective ((eval B U).comp U)) (q:V→F)
    (sym:∀ x y,B x y=B y x) (qadd:∀ x y,q (x+y)=q x+q y+B x y) :
    (∑ x:V,sign (q x))=(∑ x:Word k,sign (q (U x)))*(∑ y:(eval B U).ker,sign (q y.val)) := by
  let E:=splitNondeg B U inj
  rw [←Equiv.sum_comp E.toEquiv (fun x:V=>sign (q x)),Fintype.sum_prod_type]
  have law (x:Word k) (y:(eval B U).ker):
      sign (q (E (x,y)))=sign (q (U x))*sign (q y.val):=by
    change sign (q (U x+y.val))=_
    rw [qadd,sym,eval_total B U sym,show eval B U y.val=0 from y.property]
    simp [dot,sign_add]
  change (∑ x:Word k,∑ y:(eval B U).ker,sign (q (E (x,y))))=_
  simp only [law,←Finset.mul_sum,←Finset.sum_mul]
 
theorem complement_identify {k:ℕ} (B:DualPair V) (U:Word k→ₗ[F] V)
    (nond:Function.Injective B) (sym:∀ x y,B x y=B y x)
    (inj:Function.Injective ((eval B U).comp U))
    (w t:(eval B U).ker) (h:∀ x:(eval B U).ker,B w.val x.val=B t.val x.val) : w=t := by
  apply Subtype.ext
  apply nond
  apply LinearMap.ext
  intro x
  obtain ⟨⟨u,v⟩,rfl⟩:=(splitNondeg B U inj).surjective x
  rw [splitNondeg_val,map_add,map_add,h]
  rw [eval_total B U sym,eval_total B U sym,show eval B U w.val=0 from w.property,
    show eval B U t.val=0 from t.property]

end Binary57.Isotropic
