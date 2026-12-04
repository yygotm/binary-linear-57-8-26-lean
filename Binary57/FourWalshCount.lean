import Binary57.NineTwoCut
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 1650000

def transform4 (n:Word 4→ℤ) (y:Word 4):ℤ:=∑ x:Word 4,n x*sign (wPair x y)

theorem char_seed4 : ∀ x z:Word 4,(∑ y:Word 4,sign (wPair x y)*sign (wPair z y))=
    (if x=z then 16 else 0) := by decide +kernel
theorem gauss_seed4 : ∀ x:Word 4,(∑ y:Word 4,sign (wPair x y)*sign (hyp4 y))=
    4*sign (hyp4 x) := by decide +kernel
theorem gaussian_shift4 (n:Word 4→ℤ):
    (∑ y:Word 4,(transform4 n y+2*sign (hyp4 y))^2)=
      16*(∑ x:Word 4,(n x)^2)+16*(∑ x:Word 4,n x*sign (hyp4 x))+64 := by
  have e (y:Word 4):
      (transform4 n y+2*sign (hyp4 y))^2=(transform4 n y)^2+4*(transform4 n y*sign (hyp4 y))+4:=by
    have h:=sign_sq (hyp4 y)
    linear_combination (norm:=ring_nf) 4*h
  have h1:(∑ y:Word 4,(transform4 n y)^2)=16*(∑ x:Word 4,(n x)^2):=by
    have tmp (y:Word 4):(transform4 n y)^2=
      ∑ x:Word 4,∑ z:Word 4,(n x*n z)*(sign (wPair x y)*sign (wPair z y)) := by
      rw [transform4,pow_two,Finset.sum_mul]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _=>Finset.sum_congr rfl (fun z _=>by ring))
    simp only [tmp]
    rw [Finset.sum_comm]
    have row (x:Word 4):
        (∑ y:Word 4,∑ z:Word 4,(n x*n z)*(sign (wPair x y)*sign (wPair z y)))=
          16*(n x)^2:=by
      rw [Finset.sum_comm]
      simp only [←Finset.mul_sum,char_seed4,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      ring
    simp only [row,Finset.mul_sum]
  have h2:(∑ y:Word 4,transform4 n y*sign (hyp4 y))=
      4*∑ x:Word 4,n x*sign (hyp4 x) := by
    simp only [transform4,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [mul_assoc,←Finset.mul_sum,gauss_seed4]
    ring
  rw [Finset.sum_congr rfl (fun x _=>e x)]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,h1,h2,Finset.sum_const,Finset.card_univ,
    show Fintype.card (Word 4)=16 by decide,nsmul_eq_mul]
  ring

 

theorem count_bins4 (n:Word 4→ℕ) (cap:∀ x,n x≤2) :
    let d := (Finset.univ.filter (fun x=>n x=2)).card
    let s := (Finset.univ.filter (fun x=>n x=1)).card
    (∑ x:Word 4,n x)=s+2*d ∧
    (∑ x:Word 4,((n x:ℤ)^2))=(s:ℤ)+4*d := by
  dsimp only
  have eq (x:Word 4):n x=(if n x=1 then 1 else 0)+2*(if n x=2 then 1 else 0):=by
    have u:=cap x; interval_cases h:n x <;> decide
  have e (x:Word 4):((n x:ℤ)^2)=(if n x=1 then 1 else 0)+4*(if n x=2 then 1 else 0):=by
    have u:=cap x; interval_cases h:n x <;> decide
  constructor
  · rw [Finset.sum_congr rfl (fun x _=>eq x)]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  · rw [Finset.sum_congr rfl (fun x _=>e x)]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
end Binary57.Chart
