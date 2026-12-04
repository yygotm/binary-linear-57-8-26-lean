import Binary57.IntegerLocalPrices
namespace Binary57.LocalPrices
open scoped BigOperators
set_option maxRecDepth 8192

 
structure ScalarRow where
  height : ℕ
  parity : ℕ
  minimum : ℕ
  charged : Bool
  deriving Inhabited

def ScalarRow.admits (r:ScalarRow) (j:ℕ):Prop :=
  j≤r.height ∧ j%2=r.parity ∧ r.minimum≤j ∧ j+r.minimum≤r.height
instance (r:ScalarRow) (j:ℕ):Decidable (r.admits j) := by unfold ScalarRow.admits; infer_instance
def ScalarRow.signal (r:ScalarRow) (i:ℕ):ℤ := 4*(i:ℤ)-2*(r.height:ℤ)
def ScalarRow.cost (r:ScalarRow) (i:ℕ):ℤ := if r.charged then (i:ℤ)*(r.height-i:ℤ) else 0

def scalarOK {n k:ℕ} (t:Table n k) (rows:Fin n→ScalarRow)
    (origin:ℤ) (ch:Fin k→Fin n→ℤ) (h:ℤ) : Prop :=
  0<t.denominator ∧ (∀ x,(rows x).height≤8) ∧
  (∀ x:Fin n,∀ j:Fin 9,(rows x).admits j.val →
    t.price x≤t.denominator*(rows x).cost j.val+(∑ p,t.slope p*ch p x)*(rows x).signal j.val) ∧
  t.denominator*h≤floor t (fun _=>origin) (fun _=>64)

instance {n k:ℕ} (t:Table n k) (rows:Fin n→ScalarRow)
    (origin:ℤ) (ch:Fin k→Fin n→ℤ) (h:ℤ):Decidable (scalarOK t rows origin ch h) := by
  unfold scalarOK
  infer_instance

theorem scalar_sound {n k:ℕ} (t:Table n k) (rows:Fin n→ScalarRow) (o:ℤ)
    (ch:Fin k→Fin n→ℤ) (h:ℤ) (accepted:scalarOK t rows o ch h)
    (j:Fin n→ℕ) (each:∀ x,(rows x).admits (j x))
    (W:∀ p,
      let z:=o+∑ x,ch p x*(rows x).signal (j x)
      0≤z ∧ z≤64) :
    h≤∑ x,(rows x).cost (j x) := by
  obtain ⟨p,m,b,low⟩:=accepted
  exact sound t p h _ _ ch low (fun x=>(rows x).signal (j x)) (fun x=>(rows x).cost (j x))
    (fun x=>b x ⟨j x,by have u:=(each x).1; have v:=m x; change (rows x).height≤8 at v; omega⟩ (each x)) W

end Binary57.LocalPrices
