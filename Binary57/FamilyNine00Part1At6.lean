import Binary57.FamilyNine00ProfileData
namespace Binary57.LocalPrices.FamilyNine00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

theorem profilePart1At6 : ([52224, 52632]:List ℕ).all (fun a=>
    (survivors16.map Prod.fst).all (fun b=>candidate1 a b))=true :=by decide +kernel

end Binary57.LocalPrices.FamilyNine00
