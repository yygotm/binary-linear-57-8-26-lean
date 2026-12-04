import Binary57.NineAux28SingularModels
import Binary57.SixAuxGraphModel
import Binary57.SixAuxAxesModel
import Binary57.FamilyEleven02
import Binary57.FamilyThirteen04
import Binary57.FamilyThirteen05
import Binary57.FamilyFifteen07
import Binary57.FamilyFifteen08
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates PairNormal LocalPrices
open NineSing28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

private theorem lawEleven:
    (∀ x,FamilyEleven02.data.form x=fixedForm x) ∧
    (∀ x≠0,FamilyEleven02.data.mass x=FamilyEleven02.data.geometricHeight (Graph28.marks 0) x):=
  by decide +kernel

private theorem lawThirteen0:
    (∀ x,FamilyThirteen04.data.form x=fixedForm x) ∧
    (∀ x≠0,FamilyThirteen04.data.mass x=FamilyThirteen04.data.geometricHeight (Graph28.marks 1) x):=
  by decide +kernel

private theorem lawThirteen1:
    (∀ x,FamilyThirteen05.data.form x=fixedForm x) ∧
    (∀ x≠0,FamilyThirteen05.data.mass x=FamilyThirteen05.data.geometricHeight (Graph28.marks 2) x):=
  by decide +kernel

private theorem lawFifteen0:
    (∀ x,FamilyFifteen07.data.form x=fixedForm x) ∧
    (∀ x≠0,FamilyFifteen07.data.mass x=FamilyFifteen07.data.geometricHeight (Axes28.marks 0) x):=
  by decide +kernel
private theorem lawFifteen1:
    (∀ x,FamilyFifteen08.data.form x=fixedForm x) ∧
    (∀ x≠0,FamilyFifteen08.data.mass x=FamilyFifteen08.data.geometricHeight (Axes28.marks 1) x):=
  by decide +kernel

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem six_rank_four_singular_models (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (h:ℕ) (mh:h=5 ∨ h=6 ∨ h=7) (m:D.nConst=2*h+1) (ns:D.markSum≠0)
    (s:D.qBase D.markSum=0) (T:ExcessEvaluation D 6) (Q:Word 6→F)
    (par:∀ x,2∣wt (T.eval x)) (rank:Module.finrank F T.eval.range=4)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x):
    (h=5 ∧ Reaches FamilyEleven02.data D) ∨
    (h=6 ∧ (Reaches FamilyThirteen04.data D ∨ Reaches FamilyThirteen05.data D)) ∨
    (h=7 ∧ (Reaches FamilyFifteen07.data D ∨ Reaches FamilyFifteen08.data D)) :=by
  have ker (x:T.eval.ker):D.qBase x.val=0 :=by
    by_cases z:x.val=0
    · simp [z,qBase,halfBit]
    · rcases D.aux28_kernel_sign T Q hk ev br hi hr empty law x z with e|e
      · exact e
      · exact e.1 ▸ s
  obtain ⟨W⟩:=D.six_grid_coordinates hk ev br hr T par rank ker
  have transfer {r d:ℕ} (A:ScalarFamily r d) (E:Word 6≃ₗ[F] Word 6)
      (Z:Finset (Word 6)) (q:∀ x,D.qBase (E x)=fixedForm x)
      (z:∀ x,D.planeMarkMass (E x)=if x∈Z then 1 else 0)
      (Q:∀ x,A.form x=fixedForm x) (law:∀ x≠0,A.mass x=A.geometricHeight Z x)
      (hA:A.h=h) : Reaches A D:=by
    have f (x:Word 6):D.qBase (E x)=A.form x:=(q x).trans (Q x).symm
    obtain ⟨M,eq⟩:=family_mass A E Z f z law hk ev br hr (by rw [hA,m])
    exact ⟨M,eq ▸ f⟩
  by_cases hh:h=7
  · subst h
    obtain ⟨i,E,p,q,z⟩:=Axes28.axes_model W hk hd ev hf hi br hr empty m ns s Q law
    refine Or.inr (Or.inr ⟨rfl,?_⟩)
    fin_cases i
    · exact Or.inl (transfer FamilyFifteen07.data E _ q z lawFifteen0.1 lawFifteen0.2 rfl)
    · exact Or.inr (transfer FamilyFifteen08.data E _ q z lawFifteen1.1 lawFifteen1.2 rfl)
  · have h56:h=5 ∨ h=6:=by omega
    obtain ⟨i,E,ih,p,q,z⟩:=Graph28.graph_model W hk hd ev hf hi br hr empty h h56 m ns s Q law
    fin_cases i
    · have k:h=5:=ih.mp rfl
      exact Or.inl ⟨k,transfer FamilyEleven02.data E _ q z lawEleven.1 lawEleven.2 k.symm⟩
    · have k:h=6:=h56.resolve_left (fun t=>(by decide : (1:Fin 3)≠0) (ih.mpr t))
      exact Or.inr (Or.inl ⟨k,Or.inl (transfer FamilyThirteen04.data E _ q z lawThirteen0.1 lawThirteen0.2 k.symm)⟩)
    · have k:h=6:=h56.resolve_left (fun t=>(by decide : (2:Fin 3)≠0) (ih.mpr t))
      exact Or.inr (Or.inl ⟨k,Or.inr (transfer FamilyThirteen05.data E _ q z lawThirteen1.1 lawThirteen1.2 k.symm)⟩)

end Binary57.Chart
