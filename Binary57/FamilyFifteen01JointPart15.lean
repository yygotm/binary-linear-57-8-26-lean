import Binary57.FamilyFifteen01JointData
namespace Binary57.LocalPrices.FamilyFifteen01
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

theorem fastPart15 : ([60932, 63028, 63476]:List ℕ).all (fun a=>
    (survivors14.map Prod.fst).all (fun b=>wholeFast a b))=true:=by decide +kernel

end Binary57.LocalPrices.FamilyFifteen01
