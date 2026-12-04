import Binary57.ThirteenFortyModelReorder
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks LocalPrices
open LocalPrices.EvenAux FortyChart
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000

theorem check01_0 : (∀ x:Word 6,x≠0→numericHeight 0 (fixedPositive01 0) (update01 0 x)=M0.data.height x) ∧
    (∀ x:Word 6,(chartBit 0 (update01 0 x)).val=M0.data.quad x) := by decide +kernel


end Binary57.EightOdd
