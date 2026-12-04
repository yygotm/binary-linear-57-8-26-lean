import Binary57.JointCanonical
import Binary57.FamilyFifteen00N14
import Binary57.ScalarCachedHigh
namespace Binary57.LocalPrices.FamilyFifteen00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000
open JointCheck

def sizes : Fin 3→ℕ := ![14,14,14]
def roots : Fin 3→Fin 3 := ![0, 0, 0]
def lower (n b:ℕ):ℤ := lower14 b
theorem bounded : ∀ b∈data.masks,b<2^16 :=by decide +kernel
theorem classify (g:Fin 3) (b:ℕ) (mem:b∈data.masks):
    ScalarClaim index (sizes g) b (lower (sizes g) b) := by
  fin_cases g
  · exact classify14 b mem
  · exact classify14 b mem
  · exact classify14 b mem

def residual : List (ℕ×ℕ):=[(4133,8217), (4133,18492), (8217,18492), (12348,16425), (12348,16617), (12348,17193), (12348,22553), (12348,18492), (12348,22745), (12348,23321), (4325,8409), (4325,18492), (8409,18492), (4901,8985), (4901,18492), (8985,18492), (5093,9177), (14377,18492), (2069,16425), (2069,12348), (14569,18492), (2261,12348), (2261,16617), (15145,18492), (2837,12348), (2837,17193), (3029,17385)]
def whole (a b:ℕ):Bool :=
  if a≤b ∧ (b≤a^^^b) ∧ a^^^b∈survivors14.map Prod.fst then
    decide (profileBudget data sizes < (∑ g:Fin 3,lower (sizes g) (![a,b,a^^^b] g))+
      highTotal index sizes ![a,b,a^^^b] roots ∨ (a,b)∈residual)
  else true


def memo (p:Fin 63) (h:Fin 4):ℤ:=(#[#[8,1000,6,1000],#[8,8,8,8],#[8,1000,6,1000],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[8,1000,6,1000],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[12,12,12,12],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0]][p.val]!)[h.val]!

def wholeFast (a b:ℕ):Bool :=
  if a≤b ∧ (b≤a^^^b) ∧ a^^^b∈survivors14.map Prod.fst then
    decide (profileBudget data sizes < (∑ g:Fin 3,lower (sizes g) (![a,b,a^^^b] g))+
      cachedHigh index sizes ![a,b,a^^^b] memo ∨ (a,b)∈residual)
  else true


end Binary57.LocalPrices.FamilyFifteen00
