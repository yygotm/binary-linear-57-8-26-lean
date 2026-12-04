import Binary57.Seven5Forms
import Binary57.ScalarLinearEquiv
namespace Binary57.LocalPrices.Seven5
open BinaryBasics CodeArithmetic PairNormal
open Fifteen36 (qPoint pt5 Record)
open scoped BigOperators Classical
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

def parallel (i:ℕ):ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63][i]!
def zeroEven : ℕ := 16
noncomputable def S : (Word 5×F)≃ₗ[F] Word 6 :=
  LinearEquiv.ofBijective (sliceBasis (fun i=>pt (parallel (2^i.val))) (pt zeroEven)) (by decide +kernel)
def heights (i:ℕ):ℕ := #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,4,4,4,2,2,2,2,2,2,2,2,0,0,0,0,0,2,2,0,4,2,2,0,4,2,2,0,4,2,2,0,5,3,3,1,3,1,1,3,3,1,1,3,1,3,3,1][i]!
def v (x:Word 6):ℤ := heights (PairNormal.idx x)
def oddHeight (i:Fin 31):ℕ := heights (parallel (i.val+1))
def evenHeight (i:ℕ):ℕ := heights ((parallel i) ^^^ zeroEven)
def base (b:ℕ):ℤ :=
  ((List.range 32).map (fun i=>(if evenHeight i=2 then 1 else if evenHeight i=4 then 3 else 0)*
    (ScalarSeven.quadBit b i:ℤ))).sum
def row (n b:ℕ) (i:Fin 31):ScalarRow :=
  ⟨oddHeight i,(ScalarSeven.highBit b (i.val+1)+(n-6)/4)%2,0,true⟩

theorem parityGrid : (∀ x:Word 5,S (x,1)≠0 ∧ (v (S (x,1)):F)=0) ∧
    (∀ x:Word 5,S (x,0)≠0→(v (S (x,0)):F)=1) := by decide +kernel
theorem rowHeight : ∀ i:Fin 31,(oddHeight i:ℤ)=v (S (qPoint i,0)) := by decide +kernel
theorem onlyEven : ∀ x:Word 5,v (S (x,1))=0 ∨ v (S (x,1))=2 ∨ v (S (x,1))=4 := by decide +kernel
theorem zeroRows : ∀ i,v (S (zeros i,1))=0 := by decide +kernel
theorem square : (∑ x∈Finset.univ.erase 0,(v x)^2)=279 := by decide +kernel
theorem baseEq : ∀ j:Fin 64,base (form j)=(∑ x:Word 5,
    (if v (S (x,1))=2 then 1 else if v (S (x,1))=4 then 3 else (0:ℤ))*
      ((poly (mask16 (form j)) x).val:ℤ)) := by decide +kernel
end Binary57.LocalPrices.Seven5
