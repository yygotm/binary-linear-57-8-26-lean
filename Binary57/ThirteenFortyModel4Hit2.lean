import Binary57.ThirteenFortyModel4
namespace Binary57.LocalPrices.EvenAux.M4
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

theorem hit2 : ∀ i:Fin 8,∀ j:Fin 5,data.hitOK ⟨16+i.val,by omega⟩ j :=
  by decide +kernel

end Binary57.LocalPrices.EvenAux.M4
