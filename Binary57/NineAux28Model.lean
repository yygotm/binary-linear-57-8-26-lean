import Binary57.NineAux28Canonical
import Binary57.ScalarFamilyGeometry
import Binary57.FamilyNine04
namespace Binary57.Chart.NineQuotient28
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic SevenEval Binary57.LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

 
def splitFourTwo : Word 6 ≃ₗ[F] (Word 2 × Word 4) where
  toFun x:=(![x 4,x 5],![x 0,x 1,x 2,x 3])
  invFun p:=![p.2 0,p.2 1,p.2 2,p.2 3,p.1 0,p.1 1]
  left_inv x:=by funext i; fin_cases i <;> rfl
  right_inv p:=by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl
  map_add' x y:=by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl
  map_smul' a x:=by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl

def modelQ (x:Word 6):F:=hyper (splitFourTwo x).1+normalQ (splitFourTwo x).2

def modelMarks : Finset (Word 6) :=
  Finset.univ.filter (fun x=>wt (E5 (splitFourTwo x).2)=4 ∧ modelQ x=0)

theorem model_form (x:Word 6):modelQ x=FamilyNine04.data.form x :=
  (by decide +kernel : ∀ x:Word 6,modelQ x=FamilyNine04.data.form x) x

theorem model_mass : ∀ x≠0,FamilyNine04.data.mass x=FamilyNine04.data.geometricHeight modelMarks x :=
  by decide +kernel

theorem rename_weight (e:Equiv.Perm (Fin 5)) (x:Word 5):wt (FiveFrame.rename e x)=wt x := by
  simp only [wt,norm_eq_sum,FiveFrame.rename_eval]
  exact Equiv.sum_comp e.symm (fun i=>(x i).val)

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 5} (H:NineQuotient28 D T)

include H in
theorem fit_canonical_model (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (Q:Word 6→F)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 4 x)
    (par:∀ x,2∣wt (T.eval x)) (hf:full C) (m:D.nConst=9) :
    ∃ M:MassModel D FamilyNine04.data.mass,∀ x,D.qBase (M.coord x)=FamilyNine04.data.form x := by
  obtain ⟨E,eval⟩:=H.onto_even_five par
  have two:=H.exactly_two_frame_fours hk ev br hi hr empty Q law par hf m E eval
  obtain ⟨J,e,u,v⟩:=canonical_quotient E two
  let eq:Word 6≃ₗ[F] Word 6:=
    splitFourTwo.trans (((LinearEquiv.refl F (Word 2)).prodCongr J).trans H.E)
  have q (x:Word 6):D.qBase (eq x)=FamilyNine04.data.form x:=by
    rw [←model_form]
    change D.qBase (H.E ((splitFourTwo x).1,J (splitFourTwo x).2))=_
    rw [H.q,v]
    rfl
  have mass (x:Word 6):D.planeMarkMass (eq x)=if x∈modelMarks then 1 else 0:=by
    change D.planeMarkMass (H.E ((splitFourTwo x).1,J (splitFourTwo x).2))=_
    rw [H.mark_description hk ev br hi hr empty Q law par hf,←eval,u,rename_weight,v]
    change (if wt (E5 (splitFourTwo x).2)=4 ∧ modelQ x=0 then (1:ℤ) else 0)=_
    have mem:x∈modelMarks ↔ wt (E5 (splitFourTwo x).2)=4 ∧ modelQ x=0:=
      ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    by_cases h:x∈modelMarks
    · rw [if_pos h,if_pos (mem.mp h)]
    · rw [if_neg h,if_neg fun e=>h (mem.mpr e)]
  have h:D.nConst=2*FamilyNine04.data.h+1:=m
  obtain ⟨M,hm⟩:=family_mass FamilyNine04.data eq modelMarks q mass model_mass hk ev br hr h
  exact ⟨M,hm ▸ q⟩

end Binary57.Chart.NineQuotient28
