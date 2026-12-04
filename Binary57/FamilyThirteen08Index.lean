import Binary57.FamilyThirteen08
import Binary57.ScalarFamilyClassify
namespace Binary57.LocalPrices.FamilyThirteen08
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def input (i:Fin 64):Word 5×F:=
  ((fun j=>if (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31][i.val]!:Nat).testBit j.val then 1 else 0),#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1][i.val]!)
def index : FamilyIndex data :=
  ⟨input,by decide +kernel⟩

end Binary57.LocalPrices.FamilyThirteen08
