import Binary57.ScalarDual
namespace Binary57.LocalPrices
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

 

theorem joint_lower
    {G X P : Type*} [Fintype G] [Fintype X] [Fintype P]
    (den charge bound:ℤ) (nonneg:0≤charge)
    (group:P→G) (weight origin cap:P→ℤ)
    (cost price histogram:G→X→ℤ) (upper score:X→ℤ)
    (term:P→X→ℤ)
    (localFloor:∀ g x,price g x≤den*cost g x+histogram g x+
      ∑ p:P,if group p=g then weight p*term p x else 0)
    (localCeiling:∀ x,(∑ g:G,histogram g x)-charge*score x≤upper x)
    (scoreBound:(∑ x:X,score x)≤bound)
    (range:∀ p:P,0≤origin p+(∑ x:X,term p x) ∧
      origin p+(∑ x:X,term p x)≤cap p) :
    -charge*bound+(∑ p:P,(origin p*weight p-cap p*max (weight p) 0))+
      (∑ g:G,∑ x:X,price g x)-(∑ x:X,upper x)≤den*(∑ g:G,∑ x:X,cost g x) := by
  have fourier (p:P) :
      weight p*(origin p+∑ x:X,term p x)≤cap p*max (weight p) 0 := by
    rcases le_total 0 (weight p) with h|h
    · rw [max_eq_left h,mul_comm (cap p)]
      exact mul_le_mul_of_nonneg_left (range p).2 h
    · rw [max_eq_right h,mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg h (range p).1
  have ft := Finset.sum_le_sum (s:=Finset.univ) (fun p _=>fourier p)
  have symm (p:P):weight p*origin p=origin p*weight p:=mul_comm _ _
  simp only [mul_add,Finset.sum_add_distrib,symm] at ft
  have lt := Finset.sum_le_sum (s:=Finset.univ) (fun g _=>
    Finset.sum_le_sum (s:=Finset.univ) (fun x _=>localFloor g x))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at lt
  have each (p:P) (x:X): (∑ g:G,if group p=g then weight p*term p x else 0)=weight p*term p x := by
    simp
  have cross : (∑ g:G,∑ x:X,∑ p:P,if group p=g then weight p*term p x else 0)=
      ∑ p:P,weight p*(∑ x:X,term p x) := by
    rw [Finset.sum_comm]
    conv_lhs => enter [2,x]; rw [Finset.sum_comm]
    simp only [each]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [cross,Finset.sum_comm (f:=histogram)] at lt
  have up:=Finset.sum_le_sum (s:=Finset.univ) (fun x _=>localCeiling x)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at up ⊢
  have high:=mul_le_mul_of_nonneg_left scoreBound nonneg
  linarith only [ft,lt,up,high]
end Binary57.LocalPrices
