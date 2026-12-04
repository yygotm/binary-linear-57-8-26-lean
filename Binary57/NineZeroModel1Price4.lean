import Binary57.NineZeroModel1
namespace Binary57.NineZero.M1
open Binary57.LocalPrices.EvenAux
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000


theorem price4 : ∀ i:Fin 4,∀ b:Fin 32,
    ninePair data ⟨16+i.val,by omega⟩ b := by decide +kernel

end Binary57.NineZero.M1
