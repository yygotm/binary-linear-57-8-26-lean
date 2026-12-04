import Binary57.HeightLayers
namespace Binary57.Chart.HyperScores
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
def S (b:F) : ℤ:=if b=0 then 1 else 0
def scale (b:F) (h:ℤ) : ℤ:=if b=0 then h else 0
def c3 (b:F) (t h:ℤ) := t^3-12*t^2+32*t-21*S b+18*scale b h
def c2 (b:F) (t h:ℤ) := t^2-4*t+3*S b-4*scale b h
def time (b:F) (h:ℤ) := 2*h+1-b.val
def third {C:BinaryCode 57} (x:C) := c3 (halfBit x.val) (tval x.val) (height x.val)
def second {C:BinaryCode 57} (x:C) := c2 (halfBit x.val) (tval x.val) (height x.val)

theorem time_at {C:BinaryCode 57} (ev:∀ x:C,2∣wt x.val) (x:C) :
    tval x.val=time (halfBit x.val) (height x.val) := by
  have a:=weight_t (ev x); have b:=four_height (ev x); unfold time; omega

theorem general_totals {C:BinaryCode 57} (D:Chart C 6 2) (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) :
    (∑ x:C,third x)= -4284-36*D.nConst+72*(nonsing C).card-24*Binary60.lines C Finset.univ ∧
    (∑ x:C,second x)=392+8*D.nConst-16*(nonsing C).card := by
  obtain ⟨a,b,c⟩:=shifted_all hk hf hi ev
  have q (x:C) : S (halfBit x.val)=bitOdd x.val := by
    have v:=odd_sign ev x; rcases Binary60.Low.bitCases (halfBit x.val) with z|z <;> simp [S,chi,z,sign] at v ⊢ <;> omega
  have cut:=Finset.sum_erase_add (Finset.univ:Finset C) (fun x:C=>scale (halfBit x.val) (height x.val)) (Finset.mem_univ 0)
  change singularTotal C+scale (halfBit (0:Word 57)) (height (0:Word 57))=_ at cut
  rw [show scale (halfBit (0:Word 57)) (height (0:Word 57))= -7 by norm_num [scale,height,halfBit]] at cut
  have u:=(singular_plane hk ev hf hi D hr).2 branch
  simp only [third,second,c3,c2,q,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,a,b,c,bitOdd_sum ev,branch,←cut]
  rw [u]; constructor <;> push_cast <;> ring

theorem totals {C:BinaryCode 57} (D:Chart C 6 2) (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=9) :
    (∑ x:C,third x)= -4608+72*(nonsing C).card-24*Binary60.lines C Finset.univ ∧
    (∑ x:C,second x)=464-16*(nonsing C).card := by
  have h:=general_totals D hk ev hf hi branch hr
  rw [m] at h; exact h

end Binary57.Chart.HyperScores
