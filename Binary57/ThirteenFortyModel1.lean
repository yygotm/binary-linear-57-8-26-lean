import Binary57.ThirteenFortyData
namespace Binary57.LocalPrices.EvenAux.M1
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000

def data : Data where
  heights := fun j=>#[0,0,0,6,2,2,2,2,2,2,2,2,0,2,2,0,2,2,2,2,0,2,2,0,0,2,2,0,0,0,0,4,2,4,4,2,2,2,2,2,2,2,2,2,4,2,2,0,2,2,2,2,4,2,2,0,4,2,2,0,0,0,0,4][j.val]!
  quadratic := fun j=>#[0,0,0,1,0,1,1,1,0,1,1,1,1,1,1,0,0,1,1,1,1,1,1,0,1,1,1,0,1,0,0,0,1,1,1,0,0,1,1,1,0,1,1,1,0,0,0,1,0,1,1,1,0,0,0,1,0,0,0,1,1,0,0,0][j.val]!
  zeroRow := fun j=>⟨#[1,2,12,15,20,23,24,27,28,29,30,47,55,59,60,61,62][j.val]!,by fin_cases j <;> decide⟩
  pivots := {0,1,2,3,4,5,6,7,8,9,10,11,12,15,18,20,21}
  red := fun a i=>if (#[84,85,86,320,272,260,114344,255,873,1743,1779,49920,1366,0,0,83200,0,0,124800,0,120608,118536][a.val]!:Nat).testBit i.val then 1 else 0
  free := ⟨fun i=>⟨#[13,14,16,17,19][i.val]!,by fin_cases i <;> decide⟩, by decide⟩
  hits := fun j=>⟨#[28,0,0,28,16,19,19,16,8,21,21,8,0,2,2,0,4,26,26,4,0,1,1,0,0,31,31,0,0,0,0,0,28,0,0,28,16,19,19,16,8,21,21,8,0,2,2,0,4,26,26,4,0,1,1,0,0,31,31,0,0,0,0,0][j.val]!,by
    have b : ∀ i:Fin 64,#[28,0,0,28,16,19,19,16,8,21,21,8,0,2,2,0,4,26,26,4,0,1,1,0,0,31,31,0,0,0,0,0,28,0,0,28,16,19,19,16,8,21,21,8,0,2,2,0,4,26,26,4,0,1,1,0,0,31,31,0,0,0,0,0][i.val]!<32 := by decide
    exact b j⟩

theorem rows : ∀ a∈data.pivots,∀ j∈data.pivots,
      (∑ i,data.red a i*data.rows i j)=(if a=j then 1 else 0) :=by decide +kernel
theorem free : Finset.univ.image data.free=Finset.univ \ data.pivots :=by decide
theorem zero : ∀ i:Fin 17,(data.zeroRow i).val≠0 ∧ data.heights (data.zeroRow i)=0 :=by decide
theorem shape : (∀ x:Fin 64,data.heights x≤6 ∧ data.heights x%2=0 ∧ data.quadratic x≤1) ∧
    (∑ i:Fin 63,(data.heights i.succ)^2)=300 :=by decide +kernel

end Binary57.LocalPrices.EvenAux.M1
