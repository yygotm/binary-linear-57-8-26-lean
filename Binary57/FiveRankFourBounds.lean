import Binary57.FiveRankFourScalar
import Binary57.PairNormalBase
namespace Binary57.FiveRankFour
open BinaryBasics CodeArithmetic ScalarLinear
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def basisMask : Fin 22→Nat:=fun i=>#[16,16,16,16,16,16,16,0,16,16,1,2,16,16,1,2,0,4,8,4,8,16][i.val]!
def mat (i:Fin 22) (j:Fin 5):F:=if (basisMask i).testBit j.val then 1 else 0
def hMask (x:Word 6):Nat:=#[16,0,0,16,0,0,0,0,0,0,0,0,16,0,0,16,0,17,17,0,20,21,21,20,20,21,21,20,0,17,17,0,0,18,18,0,24,26,26,24,24,26,26,24,0,18,18,0,0,19,19,0,28,31,31,28,28,31,31,28,0,19,19,0][PairNormal.idx x]!
def reducedFeat (x:Word 6):Word 5:=fun i=>if (hMask x).testBit i.val then 1 else 0
private theorem pivot_matrix :
    ∀ a:Fin 22,∀ j:Fin 5,
      mat a j=(if a∈pivots then ∑ i:Fin 17,red a i*rows i (free j) else if free j=a then 1 else 0) := by decide +kernel
private theorem eval_matrix :
    ∀ x:Word 6,∀ j:Fin 5,(∑ a:Fin 22,feat x a*mat a j)=reducedFeat x j := by decide +kernel
private theorem coeff_eval (c:Word 5) (a:Fin 22) :
    coeff c a=∑ j:Fin 5,mat a j*c j := by
  simp only [pivot_matrix]
  by_cases m:a∈pivots
  · rw [coeff,if_pos m,(by decide : ∀ b:F,-b=b)]; simp only [m,ite_true]
  · rw [coeff,if_neg m]; simp only [m,ite_false,ite_mul,one_mul,zero_mul]

theorem reduced_form (f:Word 6→F) (d:degreeLE 2 f) (zero:∀ x,x≠0→v x=0→f x=0) :
    ∃ c:Word 5,∀ x,f x=dot (reducedFeat x) c := by
  obtain ⟨c,r⟩:=every_form f d zero
  refine ⟨c,fun x=>?_⟩
  rw [r]
  simp only [dot,coeff_eval,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [←mul_assoc,←Finset.sum_mul,eval_matrix]

def lowerMass (c:Word 5):ℤ :=
  ∑ x:Word 6, if v x=2 then ((dot (reducedFeat x) c).val:ℤ) else
    if v x=4 then 3*((dot (reducedFeat x) c).val:ℤ) else 0

theorem reduced_low0 : ∀ c:Word 5,dot (reducedFeat 0) c=0→lowerMass c≤12→c=0 := by decide +kernel
theorem reduced_low1 : ∀ c:Word 5,dot (reducedFeat 0) c=1→lowerMass c≤19→
    ∀ x:Word 6,v x=4→dot (reducedFeat x) c=0 := by decide +kernel
end Binary57.FiveRankFour
