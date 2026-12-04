import Binary57.ThirteenFortyModelReorder
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks LocalPrices
open LocalPrices.EvenAux FortyChart
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000

theorem check01_1 : (∀ x:Word 6,x≠0→numericHeight 1 (fixedPositive01 1) (update01 1 x)=M1.data.height x) ∧
    (∀ x:Word 6,(chartBit 1 (update01 1 x)).val=M1.data.quad x) := by decide +kernel


end Binary57.EightOdd
