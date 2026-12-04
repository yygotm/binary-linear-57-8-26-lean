import Binary57.HyperFiveMarks
import Binary57.FiveImageParity
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks HyperScores
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem five_wrap (f:C→ℤ) :
    (∑ z∈Finset.univ.erase (0:Word 6),∑ u,f (D.word z u))+(∑ u,f (D.word 0 u))=∑ x:C,f x := by
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  have h:=D.coords.toEquiv.sum_comp f; rw [Fintype.sum_prod_type] at h; exact h

theorem five_off_sum (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (branch:delta C=144) (m:D.nConst=5) : (∑ z∈Finset.univ.erase (0:Word 6),∑ u,D.ht z u)=90 := by
  have h:=total_height hk hf hi ev; rw [branch] at h
  have wrap:=D.five_wrap (fun x=>height x.val)
  change (∑ z∈Finset.univ.erase (0:Word 6),∑ u,D.ht z u)+(∑ u,D.ht 0 u)=_ at wrap
  have root:=D.root_height_sum hk ev (by omega); rw [m] at root
  rw [sum_four (fun u=>D.ht 0 u),show D.ht 0 0= -7 from by
    change height (D.coords (0:Word 6×Word 2)).val= -7; simp [height,halfBit]] at wrap; omega

theorem five_square (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (branch:delta C=144) : (∑ x:C,(height x.val)^2)=299-singularTotal C := by
  have pt (x:C) : (tval x.val)^2=4*(height x.val)^2+4*scale (halfBit x.val) (height x.val)+bitOdd x.val := by
    have v:=odd_sign ev x
    rw [HyperScores.time_at ev]; rcases Binary60.Low.bitCases (halfBit x.val) with q|q <;>
      simp [q,chi,sign] at v <;> simp only [time,scale,q,ZMod.val_one,ZMod.val_zero,ite_true,one_ne_zero,ite_false] <;> push_cast <;> nlinarith
  have summed:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>pt x)
  have cut:=Finset.sum_erase_add (Finset.univ:Finset C) (fun x:C=>scale (halfBit x.val) (height x.val)) (Finset.mem_univ 0)
  change singularTotal C+scale (halfBit (0:Word 57)) (height (0:Word 57))=_ at cut
  rw [show scale (halfBit (0:Word 57)) (height (0:Word 57))= -7 by norm_num [scale,height,halfBit]] at cut
  rw [(shifted_all hk hf hi ev).2.1,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    bitOdd_sum ev,branch,←cut] at summed; omega
end Binary57.Chart
