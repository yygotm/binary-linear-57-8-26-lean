import Binary57.ThirteenFortyData
namespace Binary57.LocalPrices.EvenAux.M4
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000

def data : Data where
  heights := fun j=>#[0,4,0,4,2,0,2,2,2,2,2,0,2,2,4,2,2,2,2,0,2,2,4,2,0,2,6,2,4,2,0,0,4,0,2,0,2,2,2,0,2,0,2,2,0,2,2,2,2,0,2,2,0,2,2,2,2,2,0,2,4,0,0,2][j.val]!
  quadratic := fun j=>#[0,0,0,0,0,0,1,1,0,0,1,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,1,0,1,0,1,1,0,0,1,1,0,1,0,1,0,0,1,1,0,1,0,1,0,1,0,1,0,1,0,0,1][j.val]!
  zeroRow := fun j=>⟨#[2,5,11,19,24,30,31,33,35,39,41,44,49,52,58,61,62][j.val]!,by fin_cases j <;> decide⟩
  pivots := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}
  red := fun a i=>if (#[87101,48274,87100,120704,25086,79315,104046,115698,16173,25982,75091,32321,125869,97253,94185,38478,97325,0,0,0,0,0][a.val]!:Nat).testBit i.val then 1 else 0
  free := ⟨fun i=>⟨#[17,18,19,20,21][i.val]!,by fin_cases i <;> decide⟩, by decide⟩
  hits := fun j=>⟨#[26,0,0,0,28,0,4,2,17,8,3,0,16,15,0,5,15,16,5,0,8,17,0,3,0,28,2,4,0,26,0,0,0,0,26,0,4,2,28,0,3,0,17,8,0,5,16,15,5,0,15,16,0,3,8,17,2,4,0,28,0,0,0,26][j.val]!,by
    have b : ∀ i:Fin 64,#[26,0,0,0,28,0,4,2,17,8,3,0,16,15,0,5,15,16,5,0,8,17,0,3,0,28,2,4,0,26,0,0,0,0,26,0,4,2,28,0,3,0,17,8,0,5,16,15,5,0,15,16,0,3,8,17,2,4,0,28,0,0,0,26][i.val]!<32 := by decide
    exact b j⟩

theorem rows : ∀ a∈data.pivots,∀ j∈data.pivots,
      (∑ i,data.red a i*data.rows i j)=(if a=j then 1 else 0) :=by decide +kernel
theorem free : Finset.univ.image data.free=Finset.univ \ data.pivots :=by decide
theorem zero : ∀ i:Fin 17,(data.zeroRow i).val≠0 ∧ data.heights (data.zeroRow i)=0 :=by decide
theorem shape : (∀ x:Fin 64,data.heights x≤6 ∧ data.heights x%2=0 ∧ data.quadratic x≤1) ∧
    (∑ i:Fin 63,(data.heights i.succ)^2)=300 :=by decide +kernel

end Binary57.LocalPrices.EvenAux.M4
