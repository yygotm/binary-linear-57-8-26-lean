import Binary57.ThirteenFortyModel1
namespace Binary57.LocalPrices.EvenAux.M1
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

theorem price3 : ∀ i:Fin 4,∀ b:Fin 32,
    PricePair data ⟨12+i.val,by omega⟩ b := by decide +kernel

end Binary57.LocalPrices.EvenAux.M1
