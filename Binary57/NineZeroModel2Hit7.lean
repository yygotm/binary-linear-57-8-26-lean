import Binary57.NineZeroModel2
namespace Binary57.NineZero.M2
open Binary57.LocalPrices.EvenAux
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000


theorem hit7 : ∀ i:Fin 8,∀ j:Fin 5,data.hitOK ⟨56+i.val,by omega⟩ j :=
  by decide +kernel

end Binary57.NineZero.M2
