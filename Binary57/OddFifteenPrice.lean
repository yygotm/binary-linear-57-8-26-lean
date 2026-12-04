import Binary57.OddFifteenFree
import Binary57.OddFifteenGraph
import Binary57.FamilyFifteen00Close
import Binary57.FamilyFifteen01Close
import Binary57.FamilyFifteen02Close
import Binary57.FamilyFifteen03Close

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem fixed_fifteen00 :
    (∀ x:Word 6,FamilyFifteen00.data.form x=oddQ (freeA false) (freeB false) x) ∧
    (∀ x≠0,FamilyFifteen00.data.mass x=FamilyFifteen00.data.geometricHeight
      (oddMarks (freeA false) (freeB false) (freeOmega false) (freeSix false 0) true true) x):=by decide +kernel

theorem fixed_fifteen01 :
    (∀ x:Word 6,FamilyFifteen01.data.form x=oddQ (freeA true) (freeB true) x) ∧
    (∀ x≠0,FamilyFifteen01.data.mass x=FamilyFifteen01.data.geometricHeight
      (oddMarks (freeA true) (freeB true) (freeOmega true) (freeSix true 0) true true) x):=by decide +kernel

theorem fixed_fifteen02 :
    (∀ x:Word 6,FamilyFifteen02.data.form x=oddQ (graphA false) (graphB false) x) ∧
    (∀ x≠0,FamilyFifteen02.data.mass x=FamilyFifteen02.data.geometricHeight
      (oddMarks (graphA false) (graphB false) (graphOmega false) (sixWord false 0) true true) x):=by decide +kernel

theorem fixed_fifteen03 :
    (∀ x:Word 6,FamilyFifteen03.data.form x=oddQ (graphA true) (graphB true) x) ∧
    (∀ x≠0,FamilyFifteen03.data.mass x=FamilyFifteen03.data.geometricHeight
      (oddMarks (graphA true) (graphB true) (graphOmega true) (sixWord true 0) true true) x):=by decide +kernel

end Binary57.EightOdd
