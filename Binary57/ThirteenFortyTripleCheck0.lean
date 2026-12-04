import Binary57.ThirteenFortyTripleGeometry
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks LocalPrices FortyChart PairNormal
open LocalPrices.EvenAux
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2450000

theorem three_match0 : (∀ x:Word 6,x≠0→numericHeight 3 (threeSet 0) (threeUpdate 0 x)=M4.data.height x) ∧
    (∀ x:Word 6,(chartBit 3 (threeUpdate 0 x)).val=M4.data.quad x) := by decide +kernel

end Binary57.EightOdd
