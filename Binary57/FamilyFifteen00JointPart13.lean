import Binary57.FamilyFifteen00JointData
namespace Binary57.LocalPrices.FamilyFifteen00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

theorem fastPart13 : ([21260, 21452, 22553]:List ℕ).all (fun a=>
    (survivors14.map Prod.fst).all (fun b=>wholeFast a b))=true:=by decide +kernel

end Binary57.LocalPrices.FamilyFifteen00
