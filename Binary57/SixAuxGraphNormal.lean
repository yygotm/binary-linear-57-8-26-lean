import Binary57.SixAuxWittChart
namespace Binary57.Chart.SixGrid28
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1550000

def graphCoordinates:(Plane×Plane)≃ₗ[F] (Plane×Plane) where
  toFun p:=(p.2,p.2+p.1)
  invFun x:=(x.1+x.2,x.1)
  left_inv :=by decide +kernel
  right_inv :=by decide +kernel
  map_add' a b:=by
    apply Prod.ext
    · rfl
    · change (a.2+b.2)+(a.1+b.1)=(a.2+a.1)+(b.2+b.1)
      abel
  map_smul' a p:=by
    apply Prod.ext
    · rfl
    · change a • p.2+a • p.1=a • (p.2+p.1)
      rw [smul_add]

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 6} (H:SixGrid28 D T)

theorem graph_normal
    (d:((Finset.univ.filter (fun w:Plane=>grid (H.Q (0,w)))).card)=3) :
    ∃ E:Space≃ₗ[F] Word 6,(∀ x,D.qBase (E x)=WittCoordinates.form x) ∧
      (∀ x,wt (T.eval (E x))≠6) ∧
      ∀ k l w:Plane,wt (T.eval (E ((k,l),w)))=4↔w≠0 ∧ w≠l := by
  let S:Finset Plane:=Finset.univ.filter (fun w=>grid (H.Q (0,w)))
  have sub:S⊆Finset.univ.erase 0:=by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro e
    have q:= (Finset.mem_filter.mp hx).2
    rw [e,show ((0:Plane),(0:Plane))=0 from rfl,map_zero] at q
    exact q.1 rfl
  have card:(Finset.univ.erase (0:Plane)).card=3:=by decide
  have S_eq:S=Finset.univ.erase 0:=Finset.eq_of_subset_of_card_le sub (by rw [card]; exact d.ge)
  have nonzero (x:Plane) (ne:x≠0):grid (H.Q (0,x)):=by
    have h:x∈S:=by rw [S_eq]; exact Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
    exact (Finset.mem_filter.mp h).2
  let U:=H.Q.toLinearMap.comp (LinearMap.inr F Plane Plane)
  let A:Plane→ₗ[F] Plane:=(LinearMap.fst F Plane Plane).comp U
  let B:Plane→ₗ[F] Plane:=(LinearMap.snd F Plane Plane).comp U
  have na:Function.Injective A:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x zero
    by_contra e
    exact (nonzero x e).1 zero
  have nb:Function.Injective B:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x zero
    by_contra e
    exact (nonzero x e).2 zero
  let A0:=LinearEquiv.ofBijective A ⟨na,Finite.surjective_of_injective na⟩
  let B0:=LinearEquiv.ofBijective B ⟨nb,Finite.surjective_of_injective nb⟩
  let P:=graphCoordinates.trans ((A0.prodCongr B0).trans H.Q.symm)
  have fix (w:Plane):P (0,w)=(0,w):=by
    change H.Q.symm (A (w),B (w+0))=(0,w)
    rw [add_zero]
    exact H.Q.symm_apply_apply _
  obtain ⟨J,jq,join⟩:=lift_quotient P (fun w=>congrArg Prod.fst (fix w))
  let E:=J.trans H.E
  have q (x:Space):D.qBase (E x)=WittCoordinates.form x:=by
    obtain ⟨⟨k,l⟩,w⟩:=x
    exact (H.form (J ((k,l),w))).trans (jq k l w)
  have weight (k l w:Plane):wt (T.eval (E ((k,l),w)))=wt (ExcessEvaluation.block33 (A0 w,B0 (w+l))) := by
    change wt (T.eval (H.E (J ((k,l),w))))=_
    rw [H.weight,join]
    change wt (ExcessEvaluation.block33 (H.Q (H.Q.symm (A0 w,B0 (w+l)))))=_
    rw [H.Q.apply_symm_apply]
  refine ⟨E,q,?_,fun k l w=>?_⟩
  · rintro ⟨⟨k,l⟩,w⟩
    rw [weight]
    exact missing_six_grid _
  · rw [weight,high_grid]
    change (A0 w≠0 ∧ B0 (w+l)≠0) ↔ w≠0 ∧ w≠l
    exact and_congr (not_congr A0.map_eq_zero_iff) (not_congr (B0.map_eq_zero_iff.trans (add_eq_zero_iff_eq _ _)))

end Binary57.Chart.SixGrid28
