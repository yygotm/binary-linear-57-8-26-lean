import Binary57.FiveScalarPilot
namespace Binary57.Chart.HyperScores
open Binary58 BinaryBasics CodeArithmetic
set_option maxRecDepth 8192
theorem corner_complete (b:F) (i:Fin 5) : corner b i := by
  rcases Binary60.Low.bitCases b with h|h <;> subst b <;> fin_cases i <;> decide +kernel
theorem root_corner : ∀ i j k:Fin 5,
    let a:ℤ:=i.val; let b:ℤ:=j.val; let c:ℤ:=k.val
    a+b+c=5 → -155≤residual 0 a+residual 0 b+residual 0 c := by decide +kernel
end Binary57.Chart.HyperScores
