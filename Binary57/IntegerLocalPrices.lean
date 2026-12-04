import Binary57.ScalarDual
namespace Binary57.LocalPrices
open scoped BigOperators
set_option maxRecDepth 8192

 


structure Table (n k:ℕ) where
  denominator : ℤ
  slope : Fin k→ℤ
  price : Fin n→ℤ

def floor {n k:ℕ} (t:Table n k) (origin limit:Fin k→ℤ) : ℤ :=
  (∑ y,(origin y*t.slope y-limit y*max (t.slope y) 0))+(∑ x,t.price x)

theorem sound {n k:ℕ} (t:Table n k) (d:0<t.denominator) (h:ℤ)
    (origin limit:Fin k→ℤ) (char:Fin k→Fin n→ℤ)
    (slope_ok:t.denominator*h≤floor t origin limit)
    (chosenSignal chosenCost:Fin n→ℤ)
    (localBound:∀ i,t.price i≤t.denominator*chosenCost i+(∑ j,t.slope j*char j i)*chosenSignal i)
    (walshBound:∀ j,0≤origin j+(∑ i,char j i*chosenSignal i) ∧
      origin j+(∑ i,char j i*chosenSignal i)≤limit j) :
    h≤∑ i,chosenCost i := by
  have lower:=ScalarDual.lower_bound chosenSignal chosenCost t.price origin limit t.slope char t.denominator walshBound localBound
  have e:t.denominator*h≤t.denominator*∑ i,chosenCost i:=slope_ok.trans lower
  exact le_of_mul_le_mul_left e d

end Binary57.LocalPrices
