import Binary57.NineZeroModel0
namespace Binary57.NineZero.M0
open Binary57.LocalPrices.EvenAux
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000


theorem price6 : ∀ i:Fin 4,∀ b:Fin 32,
    ninePair data ⟨24+i.val,by omega⟩ b := by decide +kernel

end Binary57.NineZero.M0
