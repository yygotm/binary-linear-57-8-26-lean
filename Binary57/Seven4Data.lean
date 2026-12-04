import Binary57.Seven4Forms
import Binary57.ScalarLinearEquiv
namespace Binary57.LocalPrices.Seven4
open BinaryBasics CodeArithmetic PairNormal
open Fifteen36 (qPoint pt5 Record)
open scoped BigOperators Classical
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

def parallel (i:ℕ):ℕ := #[0,3,5,6,9,10,12,15,16,19,21,22,25,26,28,31,32,35,37,38,41,42,44,47,48,51,53,54,57,58,60,63][i]!
def zeroEven : ℕ := 1
noncomputable def S : (Word 5×F)≃ₗ[F] Word 6 :=
  LinearEquiv.ofBijective (sliceBasis (fun i=>pt (parallel (2^i.val))) (pt zeroEven)) (by decide +kernel)
def heights (i:ℕ):ℕ := #[0,0,0,5,0,1,1,4,0,1,3,2,3,2,0,1,1,0,0,1,2,3,3,2,4,1,3,2,1,0,2,3,1,2,2,1,4,3,3,0,0,3,1,2,3,0,2,1,1,2,2,1,2,1,1,2,4,3,1,2,1,2,0,3][i]!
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
theorem baseEq : ∀ j:Fin 16,base (form j)=(∑ x:Word 5,
    (if v (S (x,1))=2 then 1 else if v (S (x,1))=4 then 3 else (0:ℤ))*
      ((poly (mask16 (form j)) x).val:ℤ)) := by decide +kernel
end Binary57.LocalPrices.Seven4
