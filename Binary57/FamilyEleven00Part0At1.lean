import Binary57.FamilyEleven00ProfileData
namespace Binary57.LocalPrices.FamilyEleven00
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

theorem profilePart0At1 : ([1992, 6960]:List ℕ).all (fun a=>
    (survivors18.map Prod.fst).all (fun b=>candidate0 a b))=true :=by decide +kernel

end Binary57.LocalPrices.FamilyEleven00
