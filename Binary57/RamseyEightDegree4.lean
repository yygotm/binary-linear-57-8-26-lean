import Binary57.RamseyEightRows
import Binary57.RamseyEightRup
namespace Binary57.RamseyEight
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
private def proof4 : List Rup.Step := [
  ([(10,false)],[338,337,1]),
  ([(11,false)],[339,337,2]),
  ([(19,false)],[339,338,7]),
  ([(12,false)],[340,337,3]),
  ([(20,false)],[340,338,8]),
  ([(28,false)],[340,339,12]),
  ([],[347,348,344,346,345,349,200])]
theorem degree4_impossible : (formula rows 4).Unsat :=
  Rup.unsat _ proof4 (by decide +kernel)
end Binary57.RamseyEight
