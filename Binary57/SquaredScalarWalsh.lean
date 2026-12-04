import Binary57.ScalarDual
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} (D:Chart C 6 2)

 

theorem squared_signal_mod (l:Word 2→+F) (n_even:2∣(D.group l).card) (p:Word 6→+F) :
    (128:ℤ) ∣ ∑ x:Word 6,(D.signedGroup l x)^2*sign (p x) := by
  let S:=D.group l
  let row (i j:Fin 57):ℤ:=if D.phase i+D.phase j=p then 1 else 0
  let pair (i j:Fin 57):ℤ:=if i<j then row i j else 0
  have ex (x:Word 6):(D.signedGroup l x)^2*sign (p x)=
      ∑ i∈S,∑ j∈S,sign (D.phase i x)*sign (D.phase j x)*sign (p x) := by
    simp only [signedGroup,S,pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro _ _
    apply Finset.sum_congr rfl; intro _ _
    rw [mul_comm (sign _) (sign _)]
  have exactPair:(∑ x:Word 6,(D.signedGroup l x)^2*sign (p x))=64*∑ i∈S,∑ j∈S,row i j := by
    simp_rw [ex]
    rw [Finset.sum_comm]
    conv_lhs => enter [2,i]; rw [Finset.sum_comm]
    have each (i j:Fin 57):(∑ x:Word 6,sign (D.phase i x)*sign (D.phase j x)*sign (p x))=64*row i j:=by
      simp only [←sign_add (D.phase i _) (D.phase j _)]
      change (∑ x:Word 6,sign ((D.phase i+D.phase j) x)*sign (p x))=64*row i j
      rw [char_pair,show (Fintype.card (Word 6):ℤ)=64 by decide]
      unfold row; split <;> ring
    simp only [each,←Finset.mul_sum]
  have diag (i:Fin 57):D.phase i+D.phase i=0:=by
    apply AddMonoidHom.ext; intro x
    exact (by decide : ∀ b:F,b+b=0) _
  have split (i j:Fin 57):row i j = (if i=j ∧ p=0 then 1 else 0)+pair i j+pair j i:=by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [pair,h,(ne_of_lt h),not_lt.mpr h.le]
    · simp [pair,row,diag,eq_comm]
    · simp [pair,row,h,(ne_of_gt h),not_lt.mpr h.le,add_comm (D.phase i) (D.phase j)]
  have diag_sum (i:Fin 57) (mi:i∈S):(∑ j∈S,if i=j ∧ p=0 then (1:ℤ) else 0)=(if p=0 then 1 else 0) := by
    by_cases z:p=0 <;> simp [z,mi,eq_comm]
  have sym : (∑ i∈S,∑ j∈S,pair j i)=∑ i∈S,∑ j∈S,pair i j := Finset.sum_comm
  rw [exactPair]
  simp_rw [split,Finset.sum_add_distrib]
  rw [Finset.sum_congr (s₁:=S) rfl diag_sum,sym]
  obtain ⟨k,hk⟩:=n_even
  have ks:(S.card:ℤ)=2*(k:ℤ):=by exact_mod_cast hk
  by_cases hz:p=0
  · refine ⟨k+(∑ i∈S,∑ j∈S,pair i j),?_⟩
    simp only [hz,ite_true,Finset.sum_const,nsmul_eq_mul,mul_one,ks]
    ring
  · refine ⟨(∑ i∈S,∑ j∈S,pair i j),?_⟩
    simp only [hz,ite_false,Finset.sum_const_zero,zero_add]
    ring
end Binary57.Chart
