import Binary57.SixAuxRankFive
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic Symplectic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1850000

variable {C:BinaryCode 57} (D:Chart C 6 2) (T:ExcessEvaluation D 6)

theorem evaluation_check (ev:∀ x:C,2∣wt x.val) (z:Word 6)
    (ker:∀ x,x∈T.eval.ker ↔ x=0∨x=z):
    ∃ a:Word 6,∀ x,D.quotientPair z x=dot (T.eval x) a :=by
  let R:=T.eval.range
  have van:T.eval.ker≤(D.quotientPair z).ker:=by
    intro x h
    rw [LinearMap.mem_ker]
    rcases (ker x).mp h with a|a
    · rw [a,map_zero]
    · rw [a]
      exact alternating ev (D.word z 0)
  let P:Module.Dual F R:=(T.eval.ker.liftQ (D.quotientPair z) van).comp
    T.eval.quotKerEquivRange.symm.toLinearMap
  have atP (x:Word 6):P (T.eval.rangeRestrict x)=D.quotientPair z x:=by
    change T.eval.ker.liftQ (D.quotientPair z) van (T.eval.quotKerEquivRange.symm ⟨T.eval x,_⟩)=_
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have inj:Function.Injective R.subtype:=Subtype.val_injective
  obtain ⟨Q,r⟩:=LinearMap.dualMap_surjective_iff.mpr inj P
  let a:Word 6:=fun i=>Q (unit 6 i)
  have qa (x:Word 6):Q x=dot x a:=by
    conv_lhs => rw [←decompose x]
    simp only [map_sum,map_smul,smul_eq_mul,dot,a]
  refine ⟨a,fun x=>?_⟩
  have e:(R.subtype.dualMap Q) (T.eval.rangeRestrict x)=P (T.eval.rangeRestrict x):=DFunLike.congr_fun r _
  change Q (T.eval x)=_ at e
  rw [qa,atP] at e
  exact e.symm

theorem short_odd_check (a:Word 6) (par:∀ x,2∣wt (T.eval x)) (odd:dot (1:Word 6) a=1):
    ∃ b:Word 6,(wt b=1∨wt b=3) ∧ ∀ x,dot (T.eval x) b=dot (T.eval x) a :=by
  have opts:wt a=1 ∨ wt a=3 ∨ wt a=5:=
    (by decide +kernel : ∀ a:Word 6,dot (1:Word 6) a=1→wt a=1 ∨ wt a=3 ∨ wt a=5) a odd
  rcases opts with t|t|t
  · exact ⟨a,Or.inl t,fun _=>rfl⟩
  · exact ⟨a,Or.inr t,fun _=>rfl⟩
  · refine ⟨a+1,Or.inl ((by decide +kernel : ∀ a:Word 6,wt a=5→wt (a+1)=1) a t),fun x=>?_⟩
    have z:dot (T.eval x) (1:Word 6)=0:=(mem_evenSix _).mpr (par x)
    rw [dot_add_right,z,add_zero]

theorem short_even_check (a:Word 6) (par:∀ x,2∣wt (T.eval x))
    (even:dot (1:Word 6) a=0) (nz:a≠0) (no:a≠1):
    ∃ b:Word 6,wt b=2 ∧ ∀ x,dot (T.eval x) b=dot (T.eval x) a :=by
  have opts:wt a=2 ∨ wt a=4:=
    (by decide +kernel : ∀ a:Word 6,dot (1:Word 6) a=0→a≠0→a≠1→wt a=2 ∨ wt a=4) a even nz no
  rcases opts with t|t
  · exact ⟨a,t,fun _=>rfl⟩
  · refine ⟨a+1,(by decide +kernel : ∀ a:Word 6,wt a=4→wt (a+1)=2) a t,fun x=>?_⟩
    have z:dot (T.eval x) (1:Word 6)=0:=(mem_evenSix _).mpr (par x)
    rw [dot_add_right,z,add_zero]

end Binary57.Chart
