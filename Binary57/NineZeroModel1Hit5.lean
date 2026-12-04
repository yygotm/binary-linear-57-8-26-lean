import Binary57.NineZeroModel1
namespace Binary57.NineZero.M1
open Binary57.LocalPrices.EvenAux
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000


theorem hit5 : ∀ i:Fin 8,∀ j:Fin 5,data.hitOK ⟨40+i.val,by omega⟩ j :=
  by decide +kernel

end Binary57.NineZero.M1
