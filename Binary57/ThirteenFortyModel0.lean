import Binary57.ThirteenFortyData
namespace Binary57.LocalPrices.EvenAux.M0
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000

def data : Data where
  heights := fun j=>#[0,4,4,4,4,2,2,2,4,2,2,2,2,0,0,0,4,2,2,2,0,2,2,2,0,2,2,2,0,2,2,2,4,2,2,2,0,2,2,2,0,2,2,2,0,2,2,2,2,0,0,0,0,2,2,2,0,2,2,2,6,0,0,0][j.val]!
  quadratic := fun j=>#[0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,0,1,1,1][j.val]!
  zeroRow := fun j=>⟨#[13,14,15,20,24,28,36,40,44,49,50,51,52,56,61,62,63][j.val]!,by fin_cases j <;> decide⟩
  pivots := {0,1,2,3,4,5,6,7,8,10,12,14,16,17,18,19,21}
  red := fun a i=>if (#[7927,23598,39469,118680,130880,123087,123191,118824,101376,0,98310,0,84480,0,81925,0,130560,12712,12312,360,0,114983][a.val]!:Nat).testBit i.val then 1 else 0
  free := ⟨fun i=>⟨#[9,11,13,15,20][i.val]!,by fin_cases i <;> decide⟩, by decide⟩
  hits := fun j=>⟨#[16,0,0,0,0,17,20,21,0,17,20,21,16,0,0,0,0,18,24,26,0,19,28,31,0,19,28,31,0,18,24,26,0,18,24,26,0,19,28,31,0,19,28,31,0,18,24,26,16,0,0,0,0,17,20,21,0,17,20,21,16,0,0,0][j.val]!,by
    have b : ∀ i:Fin 64,#[16,0,0,0,0,17,20,21,0,17,20,21,16,0,0,0,0,18,24,26,0,19,28,31,0,19,28,31,0,18,24,26,0,18,24,26,0,19,28,31,0,19,28,31,0,18,24,26,16,0,0,0,0,17,20,21,0,17,20,21,16,0,0,0][i.val]!<32 := by decide
    exact b j⟩

theorem rows : ∀ a∈data.pivots,∀ j∈data.pivots,
      (∑ i,data.red a i*data.rows i j)=(if a=j then 1 else 0) :=by decide +kernel
theorem free : Finset.univ.image data.free=Finset.univ \ data.pivots :=by decide
theorem zero : ∀ i:Fin 17,(data.zeroRow i).val≠0 ∧ data.heights (data.zeroRow i)=0 :=by decide
theorem shape : (∀ x:Fin 64,data.heights x≤6 ∧ data.heights x%2=0 ∧ data.quadratic x≤1) ∧
    (∑ i:Fin 63,(data.heights i.succ)^2)=300 :=by decide +kernel

end Binary57.LocalPrices.EvenAux.M0
