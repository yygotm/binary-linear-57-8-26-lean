import Binary57.HyperQuartet
namespace Binary57.Chart.HyperScores
open Binary58 BinaryBasics CodeArithmetic Marks
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
def fiveQuartet (b:F) (v:Fin 5) : Prop := ∀ a c d:Fin 5,
  let h:ℤ:=v.val; let i:ℤ:=a.val; let j:ℤ:=c.val; let k:ℤ:=d.val
  h%2=i%2 → h%2=j%2 → h%2=k%2 → h+i+j+k≤3+2*b.val →
  (time b h≤8 ∧ time b i≤8 ∧ time b j≤8 ∧ time b k≤8) →
  ((if b=1 ∧ h%2=1 then 96 else 0)≤
    c3 b (time b h) h+c3 b (time b i) i+c3 b (time b j) j+c3 b (time b k) k) ∧
  ((time b h≤7 ∧ time b i≤7 ∧ time b j≤7 ∧ time b k≤7) →
    c2 b (time b h) h+c2 b (time b i) i+c2 b (time b j) j+c2 b (time b k) k≤0)
instance (b:F) (v:Fin 5) : Decidable (fiveQuartet b v) := inferInstanceAs (Decidable (∀ a c d:Fin 5,_))
theorem five_pilot : fiveQuartet 1 1 := by decide +kernel
theorem all_five (b:F) (v:Fin 5) : fiveQuartet b v := by
  rcases Binary60.Low.bitCases b with z|z <;> subst b <;> fin_cases v <;> decide +kernel
end Binary57.Chart.HyperScores
