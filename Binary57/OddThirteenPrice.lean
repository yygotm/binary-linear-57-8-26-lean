import Binary57.OddThirteenStar
import Binary57.OddThirteenCounts
import Binary57.FamilyThirteen00Close
import Binary57.FamilyThirteen01Close
import Binary57.FamilyThirteen02Close

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem fixed_thirteen00 :
    (∀ x:Word 6,FamilyThirteen00.data.form x=oddQ commonA commonB x) ∧
    (∀ x≠0,FamilyThirteen00.data.mass x=FamilyThirteen00.data.geometricHeight
      (oddMarks commonA commonB (insert 0 (common13Frame shortPair)) shortPair false false) x):=by decide +kernel

theorem fixed_thirteen01 :
    (∀ x:Word 6,FamilyThirteen01.data.form x=oddQ commonA commonB x) ∧
    (∀ x≠0,FamilyThirteen01.data.mass x=FamilyThirteen01.data.geometricHeight
      (oddMarks commonA commonB (insert 0 (common13Frame longPair1)) longPair1 false false) x):=by decide +kernel

theorem fixed_thirteen02 :
    (∀ x:Word 6,FamilyThirteen02.data.form x=oddQ starA starB x) ∧
    (∀ x≠0,FamilyThirteen02.data.mass x=FamilyThirteen02.data.geometricHeight
      (oddMarks starA starB (insert 0 (starFrame)) starRoot false false) x):=by decide +kernel

end Binary57.EightOdd
