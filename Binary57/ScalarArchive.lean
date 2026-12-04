import Binary57.FastScalar
import Binary57.BinaryScalarIndex
namespace Binary57.LocalPrices.ScalarArchive
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 1750000

 

structure Price where
  coefficients:ℕ
  origin:ℕ
  lowOnly:Bool
  height:Fin 63→ℕ
  parity:Fin 63→ℕ
  denominator:ℤ
  multipliers:List (Fin 64×ℤ)
  localPrice:Fin 63→ℤ

def Price.rows (A:Price) (i:Fin 63):ScalarRow :=
  ⟨A.height i,A.parity i,0,!A.lowOnly || decide (A.height i<4)⟩

def Price.table (A:Price):Table 63 A.multipliers.length :=
  ⟨A.denominator,fun k=>(A.multipliers.get k).2,A.localPrice⟩

def Price.phase (A:Price) (k:Fin A.multipliers.length) (i:Fin 63):ℤ :=
  charSign (A.multipliers.get k).1.val i

def Price.numerator (A:Price):ℤ :=
  floor A.table (fun _=>(A.origin:ℤ)) (fun _=>64)

def Price.ceiling (A:Price):ℤ :=
  -((-A.numerator)/A.denominator)

def Price.checked (A:Price):Bool :=
  scalarCheck A.table A.rows A.origin A.phase (A.numerator/A.denominator)

 
theorem read_price (A:Price) (ok:A.checked=true) (j:Fin 63→ℕ)
    (rows:∀ i,(A.rows i).admits (j i))
    (W:∀ k:Fin A.multipliers.length,
      let z:ℤ:=(A.origin:ℤ)+∑ i,A.phase k i*(A.rows i).signal (j i)
      0≤z ∧ z≤64) :
    A.ceiling≤∑ i,(A.rows i).cost (j i) := by
  have data:=scalar_check_sound A.table A.rows A.origin A.phase _ ok
  have pos:0<A.denominator:=data.1
  have h:=ScalarDual.lower_bound (fun i=>(A.rows i).signal (j i))
    (fun i=>(A.rows i).cost (j i)) A.localPrice
    (fun _=>(A.origin:ℤ)) (fun _=>64) A.table.slope A.phase A.denominator W
    (fun i=>data.2.2.1 i ⟨j i,(rows i).1.trans_lt ((data.2.1 i).trans_lt (by decide))⟩ (rows i))
  change A.numerator≤A.denominator*(∑ i,(A.rows i).cost (j i)) at h
  have lo:-(∑ i,(A.rows i).cost (j i))≤(-A.numerator)/A.denominator:=by
    apply (Int.le_ediv_iff_mul_le pos).mpr
    rw [neg_mul,mul_comm (∑ i,(A.rows i).cost (j i))]
    exact neg_le_neg h
  unfold Price.ceiling
  linarith only [lo]

end Binary57.LocalPrices.ScalarArchive
