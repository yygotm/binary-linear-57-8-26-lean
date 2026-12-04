import Binary57.FamilyFifteen15
import Binary57.ScalarFamilyClassify
namespace Binary57.LocalPrices.FamilyFifteen15
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def input (i:Fin 64):Word 5×F:=
  ((fun j=>if (#[0,1,0,1,2,3,2,3,4,5,4,5,6,7,6,7,8,9,8,9,10,11,10,11,12,13,12,13,14,15,14,15,16,17,16,17,18,19,18,19,20,21,20,21,22,23,22,23,24,25,24,25,26,27,26,27,28,29,28,29,30,31,30,31][i.val]!:Nat).testBit j.val then 1 else 0),#[0,0,1,1,0,0,1,1,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,0,0,1,1,0,0,1,1,1,1,0,0,1,1,0,0,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,1,1,0,0,1,1,0,0][i.val]!)
def index : FamilyIndex data :=
  ⟨input,by decide +kernel⟩

end Binary57.LocalPrices.FamilyFifteen15
