import Binary57.ModelComparison
import Binary57.IsotropicSplit
namespace Binary57.Marks
open BinaryBasics CodeArithmetic Symplectic Isotropic
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
abbrev V6:=Word 6
def refSix (x:V6):F:=fModel (model 3 0) x
def gramEntry (i j:Fin 6):F:=∑ x:V6,refSix x*stdPair 3 0 (unit 6 i) x*stdPair 3 0 (unit 6 j) x
theorem gram_pilot:gramEntry 0 1=stdPair 3 0 (unit 6 0) (unit 6 1):=by decide +kernel
end Binary57.Marks
