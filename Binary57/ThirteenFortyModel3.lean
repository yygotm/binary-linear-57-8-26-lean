import Binary57.ThirteenFortyData
namespace Binary57.LocalPrices.EvenAux.M3
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000

def data : Data where
  heights := fun j=>#[0,0,2,4,4,2,2,0,4,2,2,0,0,2,0,2,2,2,0,4,2,2,2,2,2,2,2,2,0,0,2,2,2,2,0,4,2,2,2,2,2,2,2,2,0,0,2,2,2,4,6,0,0,2,2,0,0,2,2,0,4,2,0,2][j.val]!
  quadratic := fun j=>#[0,0,0,1,0,0,0,1,0,0,0,1,1,1,1,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,1,1,1,0,1,1,1,0,1,1,1,0,0,0,0,1][j.val]!
  zeroRow := fun j=>⟨#[1,7,11,12,14,18,28,29,34,44,45,51,52,55,56,59,62][j.val]!,by fin_cases j <;> decide⟩
  pivots := {0,1,2,3,4,5,6,7,8,9,10,11,12,14,17,19,21}
  red := fun a i=>if (#[61454,61455,62214,26026,38316,41038,520,89553,79968,80766,62417,62737,62238,0,41830,0,0,100052,0,75474,0,106806][a.val]!:Nat).testBit i.val then 1 else 0
  free := ⟨fun i=>⟨#[13,15,16,18,20][i.val]!,by fin_cases i <;> decide⟩, by decide⟩
  hits := fun j=>⟨#[4,0,26,0,0,31,1,0,0,1,31,0,0,26,0,4,28,2,0,0,16,21,19,8,8,19,21,16,0,0,2,28,28,2,0,0,16,21,19,8,8,19,21,16,0,0,2,28,4,0,26,0,0,31,1,0,0,1,31,0,0,26,0,4][j.val]!,by
    have b : ∀ i:Fin 64,#[4,0,26,0,0,31,1,0,0,1,31,0,0,26,0,4,28,2,0,0,16,21,19,8,8,19,21,16,0,0,2,28,28,2,0,0,16,21,19,8,8,19,21,16,0,0,2,28,4,0,26,0,0,31,1,0,0,1,31,0,0,26,0,4][i.val]!<32 := by decide
    exact b j⟩

theorem rows : ∀ a∈data.pivots,∀ j∈data.pivots,
      (∑ i,data.red a i*data.rows i j)=(if a=j then 1 else 0) :=by decide +kernel
theorem free : Finset.univ.image data.free=Finset.univ \ data.pivots :=by decide
theorem zero : ∀ i:Fin 17,(data.zeroRow i).val≠0 ∧ data.heights (data.zeroRow i)=0 :=by decide
theorem shape : (∀ x:Fin 64,data.heights x≤6 ∧ data.heights x%2=0 ∧ data.quadratic x≤1) ∧
    (∑ i:Fin 63,(data.heights i.succ)^2)=300 :=by decide +kernel

end Binary57.LocalPrices.EvenAux.M3
