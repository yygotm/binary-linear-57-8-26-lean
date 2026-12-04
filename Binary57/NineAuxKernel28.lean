import Binary57.SixAuxKernel
import Binary57.MarkSumMembership
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem nine_aux28_kernel (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (T:ExcessEvaluation D 5) (Q:Word 6→F)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 4 x)
    (sn:D.markSum≠0) :
    (D.qBase D.markSum=1→D.markSum∈T.eval.ker) ∧
      (∀ p∈T.eval.ker,D.qBase p=if p=D.markSum then D.qBase D.markSum else 0) := by
  refine ⟨fun q=>D.aux28_kernel_contains_sum T Q hk ev br hi hr empty sn q (by decide) law,fun p hp=>?_⟩
  by_cases e:p=D.markSum
  · rw [if_pos e,e]
  · rw [if_neg e]
    by_cases z:p=0
    · simp [z,qBase,halfBit]
    · have h:=D.aux28_kernel_sign T Q hk ev br hi hr empty law ⟨p,hp⟩ z
      exact h.resolve_right (fun r=>e r.1)

end Binary57.Chart
