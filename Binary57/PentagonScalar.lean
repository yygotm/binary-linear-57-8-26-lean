import Binary57.PentagonModel
import Binary57.PairNormalBase
namespace Binary57.PentagonModel
open BinaryBasics CodeArithmetic ScalarLinear PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

def sectionL : Word 5→ₗ[F] Word 6 where
  toFun x := Fin.snoc x 0
  map_add' x y := by
    funext i; refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [Fin.snoc_last,Pi.add_apply,zero_add]
    · simp only [Fin.snoc_castSucc,Pi.add_apply]
  map_smul' a x := by
    funext i; refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [Fin.snoc_last,Pi.smul_apply,RingHom.id_apply,smul_zero]
    · simp only [Fin.snoc_castSucc,Pi.smul_apply,RingHom.id_apply]

def feat (x:Word 5):Word 16:=fun i=>mono (termSet (coefficients5 i)) x
def zeros : Fin 11→Word 5 := fun i=>fun j=>pt (#[1,2,4,5,8,9,10,16,18,20,31][i.val]!) j.castSucc
def rows (i:Fin 11):Word 16:=feat (zeros i)
def pivots:Finset (Fin 16):={0,1,2,3,4,5,6,7,8,11,12}
def red (k:Fin 16):Word 11:=fun j=>if (#[644,645,646,640,660,516,1403,649,693,0,0,726,774,0,0,0][k.val]!:Nat).testBit j.val then 1 else 0
def free : Fin 5↪Fin 16 := ⟨fun i=>#[9,10,13,14,15][i.val]!,by decide⟩
def coeff (c:Word 5) (a:Fin 16):F:=
  if a∈pivots then -(∑ j:Fin 5,(∑ i,red a i*rows i (free j))*c j) else
    ∑ j:Fin 5,if free j=a then c j else 0

theorem every_form (f:Word 5→F) (d:degreeLE 2 f) (zero:∀ x,x≠0→v (sectionL x)=0→f x=0) :
    ∃ c:Word 5,∀ x,f x=dot (feat x) (coeff c) := by
  obtain ⟨b,h⟩:=coefficient_vector5 f d
  change ∀ x,f x=dot (feat x) b at h
  have rows0 (i:Fin 11):dot (rows i) b=0:=by
    change dot (feat (zeros i)) b=0
    rw [←h]
    exact zero _ ((by decide : ∀ i:Fin 11,zeros i≠0) i)
      ((by decide : ∀ i:Fin 11,v (sectionL (zeros i))=0) i)
  obtain ⟨c,rep⟩:=solve rows pivots red (by decide +kernel) free (by decide) b rows0
  refine ⟨c,fun x=>?_⟩
  rw [h,show b=coeff c from funext rep]

def reducedFeat (x:Word 5):Word 5:=fun i=>if (#[8,0,0,23,0,0,10,21,0,0,0,31,12,4,14,25,0,9,0,22,0,1,2,28,24,25,16,14,28,21,22,0][(∑ j:Fin 5,(x j).val*2^j.val)]!:Nat).testBit i.val then 1 else 0
def basisMask : Fin 16→Nat:=fun i=>#[8,8,8,8,8,8,31,8,8,1,2,8,8,4,8,16][i.val]!
def mat (i:Fin 16) (j:Fin 5):F:=if (basisMask i).testBit j.val then 1 else 0
private theorem pivot_matrix : ∀ a:Fin 16,∀ j:Fin 5,mat a j=
    (if a∈pivots then ∑ i:Fin 11,red a i*rows i (free j) else if free j=a then 1 else 0) := by decide +kernel
private theorem eval_matrix :
    ∀ x:Word 5,∀ j:Fin 5,(∑ a:Fin 16,feat x a*mat a j)=reducedFeat x j := by decide +kernel

theorem reduced_form (f:Word 5→F) (d:degreeLE 2 f) (zero:∀ x,x≠0→v (sectionL x)=0→f x=0) :
    ∃ c:Word 5,∀ x,f x=dot (reducedFeat x) c := by
  obtain ⟨c,r⟩:=every_form f d zero
  refine ⟨c,fun x=>?_⟩
  have coeff_eval (a:Fin 16):coeff c a=∑ j:Fin 5,mat a j*c j := by
    simp only [pivot_matrix]
    by_cases m:a∈pivots
    · rw [coeff,if_pos m,(by decide : ∀ b:F,-b=b)]; simp only [m,ite_true]
    · rw [coeff,if_neg m]; simp only [m,ite_false,ite_mul,one_mul,zero_mul]
  rw [r]
  simp only [dot,coeff_eval,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [←mul_assoc,←Finset.sum_mul,eval_matrix]
end Binary57.PentagonModel
