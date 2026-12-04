import Binary57.HyperScores
namespace Binary57.Chart.HyperScores
open Binary58 BinaryBasics CodeArithmetic
def residual (b:F) (h:ℤ) := (time b h)^3-48*h^2
def corner (b:F) (i:Fin 5) : Prop := ∀ j k l:Fin 5,
  let a:ℤ:=i.val; let c:ℤ:=j.val; let d:ℤ:=k.val; let e:ℤ:=l.val
  let v:=a+c+d+e
  (v=0 ∨ v=2 ∨ (b=1 ∧ v=4)) →
    4*S b-64*v+30*scale b v≤residual b a+residual b c+residual b d+residual b e ∧
    (a≤3 → c≤3 → d≤3 → e≤3 → 16*(a^2+c^2+d^2+e^2)-4*v^2≤24*v)
instance (b:F) (i:Fin 5) : Decidable (corner b i) := inferInstanceAs (Decidable (∀ j k l:Fin 5,_))
theorem corner_pilot : corner 1 0 := by decide +kernel
end Binary57.Chart.HyperScores
