import Binary57.NineSingularModelOrbit
import Binary57.ScalarFamilyGeometry
import Binary57.FamilyNine05
import Binary57.FamilyNine06
import Binary57.FamilyNine07
import Binary57.FamilyNine08
namespace Binary57.Chart.NineSing28
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates PairNormal LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2650000

def markedModel (s:ℕ):Finset (Word 6):=
  Finset.univ.filter (fun x=>fixedRegion x ∨ x=pt s)

private theorem matches_five :
    (∀ x:Word 6,FamilyNine05.data.form x=fixedForm x) ∧
    (∀ x≠0,FamilyNine05.data.mass x= FamilyNine05.data.geometricHeight (markedModel 1) x) := by decide +kernel

private theorem matches_six :
    (∀ x:Word 6,FamilyNine06.data.form x=fixedForm x) ∧
    (∀ x≠0,FamilyNine06.data.mass x= FamilyNine06.data.geometricHeight (markedModel 3) x) := by decide +kernel

private theorem matches_seven :
    (∀ x:Word 6,FamilyNine07.data.form x=fixedForm x) ∧
    (∀ x≠0,FamilyNine07.data.mass x= FamilyNine07.data.geometricHeight (markedModel 37) x) := by decide +kernel

private theorem matches_eight :
    (∀ x:Word 6,FamilyNine08.data.form x=fixedForm x) ∧
    (∀ x≠0,FamilyNine08.data.mass x= FamilyNine08.data.geometricHeight (markedModel 12) x) := by decide +kernel

variable {C:BinaryCode 57} {D:Chart C 6 2}

theorem canonical_mark_sum (E:Word 6≃ₗ[F] Word 6)
    (q:∀ x,D.qBase (E x)=fixedForm x) (Y:∀ x,D.signedMarks 4 (E x)=if fixedRegion x then 1 else 0)
    (s:D.markSum≠0) (s0:D.qBase D.markSum=0) (alone:D.signedMarks 4 D.markSum=0) :
    ∃ R:Word 6≃ₗ[F] Word 6,
      (∀ x,D.qBase (R x)=fixedForm x) ∧
      (∀ x,D.signedMarks 4 (R x)=if fixedRegion x then 1 else 0) ∧
      (R (pt 1)=D.markSum ∨ R (pt 3)=D.markSum ∨ R (pt 37)=D.markSum ∨ R (pt 12)=D.markSum) := by
  let y:=E.symm D.markSum
  have h:E y=D.markSum:=E.apply_symm_apply _
  have nz:y≠0:=by intro e; rw [e,map_zero] at h; exact s h.symm
  have zero:fixedForm y=0:=by rw [←q,h,s0]
  have notIn:¬fixedRegion y:=by
    intro e
    have f:=Y y
    rw [h,alone,if_pos e] at f
    exact zero_ne_one f
  obtain ⟨F0,fq,fm,fy⟩:=normalize_point y nz zero notIn
  refine ⟨F0.trans E,fun x=>(q (F0 x)).trans (fq x),fun x=>?_,?_⟩
  · change D.signedMarks 4 (E (F0 x))=if fixedRegion x then 1 else 0
    exact (Y _).trans (if_congr (fm x) rfl rfl)
  · rcases fy with t|t|t|t
    · exact Or.inl ((congrArg E t).trans h)
    · exact Or.inr (Or.inl ((congrArg E t).trans h))
    · exact Or.inr (Or.inr (Or.inl ((congrArg E t).trans h)))
    · exact Or.inr (Or.inr (Or.inr ((congrArg E t).trans h)))

def Reaches {r d:ℕ} (A:ScalarFamily r d) (D:Chart C 6 2) : Prop :=
  ∃ M:MassModel D A.mass,∀ x,D.qBase (M.coord x)=A.form x

theorem singular28_models (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=9) (ns:D.markSum≠0)
    (s:D.qBase D.markSum=0) (mass28:mass (D.auxG 4)=28) :
    Reaches FamilyNine05.data D ∨ Reaches FamilyNine06.data D ∨
      Reaches FamilyNine07.data D ∨ Reaches FamilyNine08.data D := by
  obtain ⟨T,Q,evT,law,_,dim⟩:=D.nine_aux_twenty_eight hk hd ev br hr hf hi empty m ns mass28
  have ker:=D.aux28_singular_kernel T Q hk ev br hi hr empty s law
  obtain ⟨H⟩:=D.singular28_chart hk ev br hr T evT dim ker
  have bits:=D.signed_marks_bit hk hd ev hf hi br hr empty 4 (by decide) (by decide) m ns s
  have one:=H.exactly_one_high_orthogonal hr hf m ns Q law bits
  obtain ⟨E,qT,weights⟩:=H.canonical_singular one
  let U:=wittBits.trans E
  have q (x:Word 6):D.qBase (U x)=fixedForm x:=qT (wittBits x)
  have Y (x:Word 6):D.signedMarks 4 (U x)=if fixedRegion x then 1 else 0:=by
    rw [D.auxiliary28_selected T Q (by decide) hr hf 4 ns law bits,q]
    change (if wt (T.eval (E (wittBits x)))=6 ∨ wt (T.eval (E (wittBits x)))=4 ∧ fixedForm x=0 then 1 else 0)=_
    rw [weights]
    have notSix:wt (canonicalSites ((wittBits x).1.2,(wittBits x).2))≠6:=by
      have w:wt (canonicalSites ((wittBits x).1.2,(wittBits x).2))≤5:=
        (Finset.card_filter_le _ _).trans (by decide)
      omega
    simp only [notSix,false_or,fixedRegion,markRegion,fixedForm]
  have marked:=D.mark_sum_membership hk hd ev hf hi br hr empty 4 (by decide) (by decide) m ns s
  have alone:D.signedMarks 4 D.markSum=0:=by
    simp [signedMarks,marked,atom,eps]
  obtain ⟨R,Rq,RY,e⟩:=canonical_mark_sum U q Y ns s alone
  have align (p:ℕ) (ep:R (pt p)=D.markSum) (r d:ℕ) (A:ScalarFamily r d)
      (h:A.h=4) (f:∀ x,A.form x=fixedForm x)
      (law:∀ x≠0,A.mass x=A.geometricHeight (markedModel p) x):Reaches A D := by
    have q (x:Word 6):D.qBase (R x)=A.form x:=(Rq x).trans (f x).symm
    have Z (x:Word 6):D.planeMarkMass (R x)=if x∈markedModel p then 1 else 0:=by
      have mem:x∈markedModel p↔fixedRegion x ∨ x=pt p:=
        ⟨fun t=>(Finset.mem_filter.mp t).2,fun t=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩⟩
      have t:=RY x
      rw [signedMarks,atom,←ep] at t
      by_cases z:x=pt p
      · have h:x∈markedModel p:=mem.mpr (Or.inr z)
        rw [if_pos h,z,ep,marked]
        decide
      · rw [if_neg (fun h=>z (R.injective h))] at t
        norm_num [eps] at t
        rw [t]
        exact if_congr (by rw [mem]; simp [z]) rfl rfl
    obtain ⟨M,e⟩:=family_mass A R (markedModel p) q Z law hk ev br hr (by rw [h,m])
    exact ⟨M,e ▸ q⟩
  rcases e with e|e|e|e
  · exact Or.inl (align _ e _ _ _ rfl matches_five.1 matches_five.2)
  · exact Or.inr (Or.inl (align _ e _ _ _ rfl matches_six.1 matches_six.2))
  · exact Or.inr (Or.inr (Or.inl (align _ e _ _ _ rfl matches_seven.1 matches_seven.2)))
  · exact Or.inr (Or.inr (Or.inr (align _ e _ _ _ rfl matches_eight.1 matches_eight.2)))

end Binary57.Chart.NineSing28
