import Binary57.Remaining112ThirteenNonzero
import Binary57.JointFitClose
import Binary57.ScalarArchivePilot
import Binary57.NineZeroAllEven

namespace Binary57.AuditStage26d
open Binary57
open LocalPrices.ScalarArchive

#check EightOdd.no_thirteen_zero_40
#check remaining112_thirteen_nonzero
#check LocalPrices.JointCheck.fit_impossible
#check NineZero.all_halves_even

#print axioms EightOdd.no_thirteen_zero_40
#print axioms remaining112_thirteen_nonzero
#print axioms LocalPrices.JointCheck.fit_impossible
#print axioms NineZero.all_halves_even
#print axioms ScalarArchivePilot.checked

def badDenominator : Price := { ScalarArchivePilot.prices[0] with denominator := 0 }

example : badDenominator.checked=false := by decide +kernel

end Binary57.AuditStage26d
