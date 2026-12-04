import Binary57.JointCanonical
import Binary57.FamilyThirteen01N12
import Binary57.FamilyThirteen01N16
import Binary57.ScalarCachedHigh
namespace Binary57.LocalPrices.FamilyThirteen01
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000
open JointCheck

def sizes : Fin 3→ℕ := ![16,16,12]
def roots : Fin 3→Fin 3 := ![0, 0, 1]
def lower (n b:ℕ):ℤ := if n=16 then lower16 b else lower12 b
theorem bounded : ∀ b∈data.masks,b<2^16 :=by decide +kernel
theorem classify (g:Fin 3) (b:ℕ) (mem:b∈data.masks):
    ScalarClaim index (sizes g) b (lower (sizes g) b) := by
  fin_cases g
  · exact classify16 b mem
  · exact classify16 b mem
  · exact classify12 b mem

def residual : List (ℕ×ℕ):=[]
def whole (a b:ℕ):Bool :=
  if a≤b ∧ True ∧ a^^^b∈survivors12.map Prod.fst then
    decide (profileBudget data sizes < (∑ g:Fin 3,lower (sizes g) (![a,b,a^^^b] g))+
      highTotal index sizes ![a,b,a^^^b] roots ∨ (a,b)∈residual)
  else true


def memo (p:Fin 63) (h:Fin 4):ℤ:=(#[#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[12,12,12,12],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[12,12,12,12],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0]][p.val]!)[h.val]!

def wholeFast (a b:ℕ):Bool :=
  if a≤b ∧ True ∧ a^^^b∈survivors12.map Prod.fst then
    decide (profileBudget data sizes < (∑ g:Fin 3,lower (sizes g) (![a,b,a^^^b] g))+
      cachedHigh index sizes ![a,b,a^^^b] memo ∨ (a,b)∈residual)
  else true


end Binary57.LocalPrices.FamilyThirteen01
