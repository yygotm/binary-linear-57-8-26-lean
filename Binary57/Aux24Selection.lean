import Binary57.EightAuxEvaluation
import Binary57.SixAuxKernel
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1650000

variable {C:BinaryCode 57} (D:Chart C 6 2)

 

theorem aux24_recover_marks {n:ℕ} (T:ExcessEvaluation D n)
    (L:Submodule F (Word 6)) (Q:L→F) (h:ℕ)
    (lawL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks h p.val)
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks h p)
    (p:Word 6) (nz:p≠0):
    4*D.planeMarkMass p=(wt (T.eval p):ℤ)-2*((D.qBase p).val:ℤ)-
      (if u:p∈L then (4:ℤ)*(Q ⟨p,u⟩).val else 2)-4*eps h*(if p=D.markSum then 1 else 0) :=by
  by_cases x:p∈L
  · have r:=lawL ⟨p,x⟩ nz
    change (wt (T.eval p):ℤ)=2*((D.qBase p).val:ℤ)+4*(Q ⟨p,x⟩).val+
      4*D.signedMarks h p at r
    rw [signedMarks,atom] at r
    rw [dif_pos x]
    nlinarith
  · have r:=lawO _ x
    rw [signedMarks,atom] at r
    rw [dif_neg x]
    nlinarith

theorem aux24_nonsingular_weight {n:ℕ} (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (T:ExcessEvaluation D n)
    (L:Submodule F (Word 6)) (Q:L→F) (h:ℕ)
    (lawL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks h p.val)
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks h p)
    (p:Word 6) (nz:p≠0) (one:D.qBase p=1):
    (wt (T.eval p):ℤ)=(if u:p∈L then (2:ℤ)+4*(Q ⟨p,u⟩).val else 4)+
      (if p=D.markSum then 4*eps h else 0):=by
  have a:=D.aux24_recover_marks T L Q h lawL lawO p nz
  rw [D.mark_singular hk ev br hi hr empty p one,one,ZMod.val_one] at a
  by_cases b:p∈L
  · rw [dif_pos b] at a ⊢
    by_cases c:p=D.markSum <;> simp only [c,ite_true,ite_false,mul_one,mul_zero,Nat.cast_one] at a ⊢ <;> omega
  · rw [dif_neg b] at a ⊢
    by_cases c:p=D.markSum <;> simp only [c,ite_true,ite_false,mul_one,mul_zero,Nat.cast_one] at a ⊢ <;> omega

end Binary57.Chart
