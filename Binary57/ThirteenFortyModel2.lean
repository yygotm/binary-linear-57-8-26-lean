import Binary57.ThirteenFortyData
namespace Binary57.LocalPrices.EvenAux.M2
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000

def data : Data where
  heights := fun j=>#[0,0,0,4,4,2,2,2,6,2,2,0,0,0,0,2,2,2,2,4,2,2,2,0,0,2,2,2,0,2,2,2,2,2,2,4,2,2,2,0,0,2,2,2,0,2,2,2,2,4,4,0,0,2,2,2,2,2,2,0,4,0,0,2][j.val]!
  quadratic := fun j=>#[0,0,0,1,0,0,0,1,0,0,0,1,1,1,1,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,1,1,1,0,1,1,1,0,1,1,1,0,0,0,0,1][j.val]!
  zeroRow := fun j=>⟨#[1,2,11,12,13,14,23,24,28,39,40,44,51,52,59,61,62][j.val]!,by fin_cases j <;> decide⟩
  pivots := {0,1,2,3,4,5,6,7,8,9,10,11,12,14,17,19,21}
  red := fun a i=>if (#[27332,27333,27334,3072,26316,100344,2056,111027,120673,114108,77143,24819,27374,0,52628,0,0,3456,0,101232,0,115892][a.val]!:Nat).testBit i.val then 1 else 0
  free := ⟨fun i=>⟨#[13,15,16,18,20][i.val]!,by fin_cases i <;> decide⟩, by decide⟩
  hits := fun j=>⟨#[12,0,0,0,0,5,1,8,8,1,5,0,0,0,0,12,20,2,26,0,16,15,19,0,0,19,15,16,0,26,2,20,20,2,26,0,16,15,19,0,0,19,15,16,0,26,2,20,12,0,0,0,0,5,1,8,8,1,5,0,0,0,0,12][j.val]!,by
    have b : ∀ i:Fin 64,#[12,0,0,0,0,5,1,8,8,1,5,0,0,0,0,12,20,2,26,0,16,15,19,0,0,19,15,16,0,26,2,20,20,2,26,0,16,15,19,0,0,19,15,16,0,26,2,20,12,0,0,0,0,5,1,8,8,1,5,0,0,0,0,12][i.val]!<32 := by decide
    exact b j⟩

theorem rows : ∀ a∈data.pivots,∀ j∈data.pivots,
      (∑ i,data.red a i*data.rows i j)=(if a=j then 1 else 0) :=by decide +kernel
theorem free : Finset.univ.image data.free=Finset.univ \ data.pivots :=by decide
theorem zero : ∀ i:Fin 17,(data.zeroRow i).val≠0 ∧ data.heights (data.zeroRow i)=0 :=by decide
theorem shape : (∀ x:Fin 64,data.heights x≤6 ∧ data.heights x%2=0 ∧ data.quadratic x≤1) ∧
    (∑ i:Fin 63,(data.heights i.succ)^2)=300 :=by decide +kernel

end Binary57.LocalPrices.EvenAux.M2
