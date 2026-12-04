import Binary57.ScalarDual
namespace Binary57.ScalarLinear
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

 


theorem complete {n m:ℕ} (rows:Fin m→Word n) (pivots:Finset (Fin n))
    (reduce:Fin n→Word m)
    (cert:∀ k∈pivots,∀ j∈pivots,(∑ i,reduce k i*rows i j)=(if k=j then 1 else 0))
    (b:Word n) (zero:∀ i,dot (rows i) b=0) :
    ∀ k∈pivots,b k= -(∑ j∈Finset.univ \ pivots,(∑ i,reduce k i*rows i j)*b j) := by
  intro k hk
  let r:Word n:=fun j=>∑ i,reduce k i*rows i j
  have h:dot r b=0 := by
    change (∑ j,(∑ i,reduce k i*rows i j)*b j)=0
    simp only [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp only [←Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro i _
    change reduce k i*dot (rows i) b=0
    rw [zero,mul_zero]
  have decomp:=Finset.sum_sdiff (f:=fun j=>r j*b j) (Finset.subset_univ pivots)
  have p : (∑ j∈pivots,r j*b j)=b k := by
    rw [Finset.sum_congr rfl (fun j hj=>congrArg (fun x:F=>x*b j) (cert k hk j hj))]
    simp [ite_mul,hk]
  change dot r b=0 at h
  rw [p,show (∑ j:Fin n,r j*b j)=dot r b from rfl,h] at decomp
  exact eq_neg_of_add_eq_zero_right decomp
end Binary57.ScalarLinear
