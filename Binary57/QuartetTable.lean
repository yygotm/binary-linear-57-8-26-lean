import Binary57.HyperQuartet
namespace Binary57.Chart.HyperScores
open BinaryBasics CodeArithmetic
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem all_quartets (b:F) (v:Fin 5) : quartet b v := by
  rcases Binary60.Low.bitCases b with z|z <;> subst b <;> fin_cases v <;> decide +kernel
end Binary57.Chart.HyperScores
