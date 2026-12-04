import Binary57.ScalarDual
namespace Binary57.ScalarSeven
open scoped BigOperators

def parity (x n : Nat) := ((List.range n).countP (fun i => x.testBit i))%2
def ch (p x : Nat) : ℤ := if parity (p &&& x) 5=0 then 1 else -1
def monomialMasks : List Nat := [0,1,2,4,8,16,3,5,9,17,6,10,18,12,20,24]
def quadBit (b i : Nat) := ((List.range 16).countP (fun j =>
  b.testBit j && (i &&& monomialMasks[j]! == monomialMasks[j]!)))%2
def highBit (b i : Nat) := quadBit (b &&& 65472) i
def plane (i:Nat) := ((if i.testBit 0 then 3 else 0) ^^^ (if i.testBit 1 then 5 else 0) ^^^
  (if i.testBit 2 then 9 else 0) ^^^ (if i.testBit 3 then 16 else 0) ^^^ (if i.testBit 4 then 32 else 0))
def q (x:Nat) := ([3,24,12,20,33,34,10]:List Nat).countP (fun j => x &&& j == j) % 2
def height (x:Nat) := if x=0 then 0 else
  ([1,5,2,6,8,40,16]:List Nat).countP (fun z => (q (x ^^^ z) ^^^ q x ^^^ q z)==1) + 2*q x - 3

structure Cert (t : Nat) where
  den : ℤ
  freq : Fin t → Nat
  slope : Fin t → ℤ
  price : Fin 31 → ℤ

def signal (v j:Nat) : ℤ := 4*(j:ℤ)-2*v
def cost (v j:Nat) : ℤ := (j:ℤ)*(v-j:ℤ)

def legal (n b i j:Nat) := j≤height (plane i) ∧ j%2=(((n-6)/4)%2 ^^^ highBit b i)
instance (n b i j:Nat) : Decidable (legal n b i j) := inferInstanceAs (Decidable (_ ∧ _))

def base (b:Nat) := ((List.range 32).map (fun i =>
  (if height (1 ^^^ plane i)=2 then 1 else 3)*quadBit b i)).sum

def budget (n:Nat) : ℤ :=
  (4*(((List.range 64).map (fun x => (height x:ℤ)^2)).sum) - 64*n+(n:ℤ)^2)/16

 

def valid {t} (c:Cert t) (n b:Nat) : Prop :=
  0<c.den ∧ (∀ i:Fin 31,height (plane (i.val+1))≤5) ∧
  (∀ i:Fin 31,∀ u:Fin 6,legal n b (i.val+1) u.val →
    c.price i≤c.den*cost (height (plane (i.val+1))) u.val+
    (∑ k:Fin t,c.slope k*ch (c.freq k) (i.val+1))*signal (height (plane (i.val+1))) u.val) ∧
  c.den*budget n<c.den*base b+
    (∑ k:Fin t,((n:ℤ)*c.slope k-64*max (c.slope k) 0))+(∑ i,c.price i)
instance {t} (c:Cert t) (n b:Nat) : Decidable (valid c n b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem excludes {t} (c:Cert t) (n b:Nat) (ok:valid c n b) (j:Fin 31 → ℕ)
    (rows:∀ i,legal n b (i.val+1) (j i))
    (walsh:∀ k:Fin t,
      let x:ℤ := n+(∑ i:Fin 31,ch (c.freq k) (i.val+1)*signal (height (plane (i.val+1))) (j i))
      0≤x ∧ x≤64) :
    budget n<(base b:ℤ)+∑ i:Fin 31,cost (height (plane (i.val+1))) (j i) := by
  obtain ⟨pos,cap,localB,strict⟩ := ok
  have loc (i:Fin 31) := localB i ⟨j i,by have := (rows i).1; have := cap i; omega⟩ (rows i)
  have bound := ScalarDual.lower_bound
    (fun i:Fin 31 => signal (height (plane (i.val+1))) (j i))
    (fun i:Fin 31 => cost (height (plane (i.val+1))) (j i)) c.price
    (fun _ => (n:ℤ)) (fun _ => (64:ℤ)) c.slope
    (fun k (i:Fin 31) => ch (c.freq k) (i.val+1)) c.den walsh loc
  by_contra! contrary
  have e := mul_le_mul_of_nonneg_left contrary pos.le
  rw [mul_add] at e; linarith

end Binary57.ScalarSeven
