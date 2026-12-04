import Binary57.FamilyThirteen00
import Binary57.ScalarFamilyClassify
namespace Binary57.LocalPrices.FamilyThirteen00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def input (i:Fin 64):Word 5×F:=
  ((fun j=>if (#[0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,16,17,17,18,18,19,19,20,20,21,21,22,22,23,23,24,24,25,25,26,26,27,27,28,28,29,29,30,30,31,31][i.val]!:Nat).testBit j.val then 1 else 0),#[0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0][i.val]!)
def index : FamilyIndex data :=
  ⟨input,by decide +kernel⟩

end Binary57.LocalPrices.FamilyThirteen00
