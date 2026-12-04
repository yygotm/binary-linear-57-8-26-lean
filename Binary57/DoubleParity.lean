import Binary57.PeakSpectrum
namespace Binary57.DoublePeak
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
abbrev V := Word 4
def spike (d x : V) : F := ((atom (0:V) x+atom d x : ℤ):F)
def bitValue (d l : V) (c : F) (x : V) : F := spike d x+dot x l+c
def smallBit (d l : V) (c : F) (x : V) : ℤ := (bitValue d l c x).val

theorem toggle (d l : V) (ne : d≠0) (c : F) (x : V) :
    smallBit d l c x=((dot x l+c).val:ℤ)+sign c*atom 0 x+
      sign (dot d l+c)*atom d x := by
  by_cases z : x=0
  · subst x; simp only [smallBit,bitValue,spike,atom,ite_true,if_neg (Ne.symm ne),dot,
      Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,add_zero,Int.cast_one,mul_zero,mul_one]
    exact (by decide : ∀ b : F,((1+b).val:ℤ)=b.val+sign b) _
  · by_cases a : x=d
    · subst x; simp only [smallBit,bitValue,spike,atom,ite_true,if_neg ne,zero_add,Int.cast_one,mul_one,mul_zero,add_zero,add_assoc]
      exact (by decide : ∀ b : F,((1+b).val:ℤ)=b.val+sign b) _
    · simp [smallBit,bitValue,spike,atom,z,a]

theorem transform (d l : V) (ne : d≠0) (c : F) (ξ : V) :
    2*walsh (smallBit d l c) ξ=(if ξ=0 then 16 else 0)-
      (if ξ=l then 16*sign c else 0)+2*sign c*(1+sign (dot d l)*sign (dot ξ d)) := by
  have bit (x : V) : 2*((dot x l+c).val:ℤ)*sign (dot ξ x)=sign (dot x ξ)-sign c*sign (dot x (l+ξ)) := by
    rw [dot_comm ξ x,show ∀ t : F,2*(t.val:ℤ)=1-sign t by decide]
    simp only [dot_add_right,sign_add]; ring
  have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => bit x)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,char_orthogonal,char_orthogonal] at e
  have w := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => congrArg (fun y : ℤ => 2*y*sign (dot ξ x)) (toggle d l ne c x))
  simp only [mul_add,add_mul,Finset.sum_add_distrib] at w
  have atoms (s : ℤ) (p : V) : (∑ x : V,2*(s*atom p x)*sign (dot ξ x))=2*s*sign (dot ξ p) := by
    simp [atom,mul_ite,ite_mul]
  rw [atoms,atoms,e] at w
  change 2*(∑ x : V,smallBit d l c x*sign (dot ξ x))=_
  rw [Finset.mul_sum]; simp only [←mul_assoc]
  rw [w]
  simp only [add_eq_zero_iff_eq,sign_add,show dot ξ 0=0 by simp [dot],show sign 0=1 by decide]
  simp only [show (l=ξ) ↔ ξ=l from eq_comm]
  split_ifs <;> ring

def typeWeight (d l : V) (c : F) : Nat :=
  if l=0 then (if c=0 then 2 else 14) else if dot d l=0 then (if c=0 then 10 else 6) else 8

theorem parity_mass (d l : V) (ne : d≠0) (c : F) :
    (∑ x,smallBit d l c x)=(typeWeight d l c:ℤ) := by
  have w0 : walsh (smallBit d l c) 0=∑ x,smallBit d l c x := by simp [walsh,dot,sign]
  have h := transform d l ne c 0
  rw [w0,if_pos rfl,show dot (0:V) d=0 by simp [dot],show sign 0=1 by decide,mul_one] at h
  have e : 2*(typeWeight d l c:ℤ)=16-(if (0:V)=l then 16*sign c else 0)+2*sign c*(1+sign (dot d l)) := by
    by_cases hl : l=0
    · subst l; rcases (by decide : ∀ v : F,v=0 ∨ v=1) c with rfl|rfl <;> simp [typeWeight,sign,dot]
    · rw [if_neg (Ne.symm hl)]
      by_cases dl : dot d l=0 <;> rcases (by decide : ∀ v : F,v=0 ∨ v=1) c with rfl|rfl <;>
        norm_num [typeWeight,hl,dl,sign]
  linarith only [h,e]

 
theorem walsh_bounds (h : V → ℤ) (nn : ∀ u,0≤h u) (ξ : V) :
    -(∑ u,h u)≤walsh h ξ ∧ walsh h ξ≤∑ u,h u := by
  have p (u : V) : -(h u)≤h u*sign (dot ξ u) ∧ h u*sign (dot ξ u)≤h u := by
    have := nn u; rcases (by decide : ∀ v : F,sign v=1 ∨ sign v= -1) (dot ξ u) with b|b <;> rw [b] <;> omega
  constructor
  · rw [←Finset.sum_neg_distrib]; exact Finset.sum_le_sum (fun u _ => (p u).1)
  · exact Finset.sum_le_sum (fun u _ => (p u).2)

end Binary57.DoublePeak
