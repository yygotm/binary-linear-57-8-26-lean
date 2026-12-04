import Binary57.FamilyFifteen03JointData
namespace Binary57.LocalPrices.FamilyFifteen03
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

theorem fastPart14 : ([52700, 53309, 56441]:List ℕ).all (fun a=>
    (survivors14.map Prod.fst).all (fun b=>wholeFast a b))=true:=by decide +kernel

end Binary57.LocalPrices.FamilyFifteen03
