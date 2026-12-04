import Binary57.ScalarProfileClose
import Binary57.ScalarCachedHigh
import Binary57.FamilyEleven00N10
import Binary57.FamilyEleven00N14
import Binary57.FamilyEleven00N18
namespace Binary57.LocalPrices.FamilyEleven00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000
open JointCheck

 
theorem bounded : ∀ b∈data.masks,b<2^16 := by decide +kernel

def sizes0 : Fin 3→ℕ := ![18,18,10]
def roots0 : Fin 3→Fin 3 := ![0,0,2]
def lower0 (g:Fin 3):ℕ→ℤ := ![lower18,lower18,lower10] g

def memo0 (p:Fin 63) (h:Fin 4):ℤ:=
  (#[#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[12,12,12,12],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[8,8,8,8],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0]][p.val]!)[h.val]!
theorem covers0 (g:Fin 3) (b:ℕ) (mem:b∈data.masks):
    ScalarClaim index (sizes0 g) b (lower0 g b) := by
  fin_cases g
  · exact classify18 b mem
  · exact classify18 b mem
  · exact classify10 b mem

def candidate0 (a b:ℕ):Bool :=
  if a^^^b∈survivors10.map Prod.fst then
    decide (profileBudget data sizes0 < (∑ g:Fin 3,lower0 g (![a,b,a^^^b] g))+
      cachedHigh index sizes0 ![a,b,a^^^b] memo0)
  else true
def sizes1 : Fin 3→ℕ := ![18,14,14]
def roots1 : Fin 3→Fin 3 := ![0,1,1]
def lower1 (g:Fin 3):ℕ→ℤ := ![lower18,lower14,lower14] g

def memo1 (p:Fin 63) (h:Fin 4):ℤ:=
  (#[#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[12,12,12,12],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[8,8,8,8],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0]][p.val]!)[h.val]!
theorem covers1 (g:Fin 3) (b:ℕ) (mem:b∈data.masks):
    ScalarClaim index (sizes1 g) b (lower1 g b) := by
  fin_cases g
  · exact classify18 b mem
  · exact classify14 b mem
  · exact classify14 b mem

def candidate1 (a b:ℕ):Bool :=
  if a^^^b∈survivors14.map Prod.fst then
    decide (profileBudget data sizes1 < (∑ g:Fin 3,lower1 g (![a,b,a^^^b] g))+
      cachedHigh index sizes1 ![a,b,a^^^b] memo1)
  else true

end Binary57.LocalPrices.FamilyEleven00
