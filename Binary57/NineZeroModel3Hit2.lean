import Binary57.NineZeroModel3
namespace Binary57.NineZero.M3
open Binary57.LocalPrices.EvenAux
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000


theorem hit2 : ∀ i:Fin 8,∀ j:Fin 5,data.hitOK ⟨16+i.val,by omega⟩ j :=
  by decide +kernel

end Binary57.NineZero.M3
