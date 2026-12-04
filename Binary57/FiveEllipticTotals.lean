import Binary57.HyperScores
namespace Binary57.Chart.HyperScores
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
theorem elliptic_totals {C:BinaryCode 57} (D:Chart C 6 2) (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=112)
    (hr:Module.finrank F (radical C)=2) :
    (∑ x:C,third x)= -3684+36*D.nConst-72*(nonsing C).card-24*Binary60.lines C Finset.univ ∧
    (∑ x:C,second x)=312-8*D.nConst+16*(nonsing C).card := by
  obtain ⟨a,b,c⟩:=shifted_all hk hf hi ev
  have q (x:C) : S (halfBit x.val)=bitOdd x.val := by
    have v:=odd_sign ev x; rcases Binary60.Low.bitCases (halfBit x.val) with z|z <;> simp [S,chi,z,sign] at v ⊢ <;> omega
  have cut:=Finset.sum_erase_add (Finset.univ:Finset C) (fun x:C=>scale (halfBit x.val) (height x.val)) (Finset.mem_univ 0)
  change singularTotal C+scale (halfBit (0:Word 57)) (height (0:Word 57))=_ at cut
  rw [show scale (halfBit (0:Word 57)) (height (0:Word 57))= -7 by norm_num [scale,height,halfBit]] at cut
  have u:=(singular_plane hk ev hf hi D hr).1 branch
  simp only [third,second,c3,c2,q,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,a,b,c,bitOdd_sum ev,branch,←cut]
  rw [u]; constructor <;> push_cast <;> ring

end Binary57.Chart.HyperScores
