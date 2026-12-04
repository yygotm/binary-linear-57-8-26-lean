import Binary57.ThirteenFortyModel3
namespace Binary57.LocalPrices.EvenAux.M3
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

theorem price4 : ∀ i:Fin 4,∀ b:Fin 32,
    PricePair data ⟨16+i.val,by omega⟩ b := by decide +kernel

end Binary57.LocalPrices.EvenAux.M3
