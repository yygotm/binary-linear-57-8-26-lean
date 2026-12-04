import Binary57.HyperScores
namespace Binary57.Chart.HyperScores
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
def quartet (b:F) (v:Fin 5) : Prop := ∀ a c d:Fin 5,
  let h:ℤ:=v.val; let i:ℤ:=a.val; let j:ℤ:=c.val; let k:ℤ:=d.val
  h%2=i%2 → h%2=j%2 → h%2=k%2 → h+i+j+k≤5+2*b.val →
  (time b h≤8 ∧ time b i≤8 ∧ time b j≤8 ∧ time b k≤8) →
  ((if b=1 ∧ h%2=1 then 48 else 0)≤
    c3 b (time b h) h+c3 b (time b i) i+c3 b (time b j) j+c3 b (time b k) k) ∧
  ((time b h≤7 ∧ time b i≤7 ∧ time b j≤7 ∧ time b k≤7) →
    c2 b (time b h) h+c2 b (time b i) i+c2 b (time b j) j+c2 b (time b k) k≤0)
instance (b:F) (v:Fin 5) : Decidable (quartet b v) := inferInstanceAs (Decidable (∀ a c d:Fin 5,_))
theorem pilot : quartet 1 1 := by decide +kernel
end Binary57.Chart.HyperScores
