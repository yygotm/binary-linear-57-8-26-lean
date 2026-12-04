import Binary57.ScalarProfileClose
import Binary57.ScalarCachedHigh
import Binary57.FamilyNine00N12
import Binary57.FamilyNine00N16
import Binary57.FamilyNine00N20
namespace Binary57.LocalPrices.FamilyNine00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000
open JointCheck

 
theorem bounded : ∀ b∈data.masks,b<2^16 := by decide +kernel

def sizes0 : Fin 3→ℕ := ![20,16,12]
def roots0 : Fin 3→Fin 3 := ![0,1,2]
def lower0 (g:Fin 3):ℕ→ℤ := ![lower20,lower16,lower12] g

def memo0 (p:Fin 63) (h:Fin 4):ℤ:=
  (#[#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,8,8,8],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,8,8,8],#[0,0,0,0],#[8,1000,6,1000],#[8,1000,6,1000],#[0,0,0,0],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000]][p.val]!)[h.val]!
theorem covers0 (g:Fin 3) (b:ℕ) (mem:b∈data.masks):
    ScalarClaim index (sizes0 g) b (lower0 g b) := by
  fin_cases g
  · exact classify20 b mem
  · exact classify16 b mem
  · exact classify12 b mem

def candidate0 (a b:ℕ):Bool :=
  if a^^^b∈survivors12.map Prod.fst then
    decide (profileBudget data sizes0 < (∑ g:Fin 3,lower0 g (![a,b,a^^^b] g))+
      cachedHigh index sizes0 ![a,b,a^^^b] memo0)
  else true
def sizes1 : Fin 3→ℕ := ![16,16,16]
def roots1 : Fin 3→Fin 3 := ![1,1,1]
def lower1 (g:Fin 3):ℕ→ℤ := ![lower16,lower16,lower16] g

def memo1 (p:Fin 63) (h:Fin 4):ℤ:=
  (#[#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[12,12,12,12],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[12,12,12,12],#[0,0,0,0],#[8,1000,6,1000],#[8,1000,6,1000],#[0,0,0,0],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000]][p.val]!)[h.val]!
theorem covers1 (g:Fin 3) (b:ℕ) (mem:b∈data.masks):
    ScalarClaim index (sizes1 g) b (lower1 g b) := by
  fin_cases g
  · exact classify16 b mem
  · exact classify16 b mem
  · exact classify16 b mem

def candidate1 (a b:ℕ):Bool :=
  if a^^^b∈survivors16.map Prod.fst then
    decide (profileBudget data sizes1 < (∑ g:Fin 3,lower1 g (![a,b,a^^^b] g))+
      cachedHigh index sizes1 ![a,b,a^^^b] memo1)
  else true

end Binary57.LocalPrices.FamilyNine00
