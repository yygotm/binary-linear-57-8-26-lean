import Binary57.FamilyThirteen01JointData
namespace Binary57.LocalPrices.FamilyThirteen01
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

theorem fastPart3 : ([18351, 23727, 24495]:List ℕ).all (fun a=>
    (survivors16.map Prod.fst).all (fun b=>wholeFast a b))=true:=by decide +kernel

end Binary57.LocalPrices.FamilyThirteen01
