import Binary57.EllipticPrices
import Binary57.EllipticKinds
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 1300000
def priceIndex : Kind57→Fin 21
  | none => 0
  | some (i,false) => ⟨1+2*i.val,by omega⟩
  | some (i,true) => ⟨2+2*i.val,by omega⟩
def price (r:Fin 4) (t:Kind57):ℤ:=priceArray r (priceIndex t)
def pairResidual (a b:Kind57) (i j:Fin 4):ℤ:=residualPair (uKind i a) (uKind j a) (tKind i a) (tKind j a)
    (uKind i b) (uKind j b) (tKind i b) (tKind j b) (-(chiKind a*chiKind b))
def charge (r:Fin 4) (a b:Kind57):ℤ:=price r a+price r b+∑ i:Fin 4,∑ j:Fin 4,multiplier r i j*pairResidual a b i j
def coversPair (r:Fin 4) (a b:Kind57):Prop:=0<pop r a → 0<pop r b → (a=none → b=pivotKind) →
    (b=none → a=pivotKind) → 22≤bKind a+bKind b → bKind a+bKind b≤34 → bKind a≤bKind b+22 →
    bKind b≤bKind a+22 → 0≤charge r a b
instance (r:Fin 4) (a b:Kind57):Decidable (coversPair r a b):=inferInstanceAs (Decidable (_ → _ → _ → _ → _ → _ → _ → _ → _))
theorem pair_price_pilot : ∀ b:Kind57,coversPair 0 (some (1,true)) b := by decide +kernel
end Binary57.Marks
