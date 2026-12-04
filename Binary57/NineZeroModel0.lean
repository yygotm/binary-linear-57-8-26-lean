import Binary57.NineZeroPrice
namespace Binary57.NineZero.M0
open Binary57.LocalPrices.EvenAux
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000


def data : Data where
  heights := fun j=>#[0,0,0,0,0,2,4,2,0,2,2,4,0,4,2,2,0,0,2,2,2,4,0,2,0,2,4,2,2,2,2,2,0,2,0,2,2,2,2,2,2,2,4,0,0,2,2,4,0,2,2,0,0,4,2,2,2,2,2,2,2,0,2,4][j.val]!
  quadratic := fun j=>#[0,0,0,0,0,0,1,1,0,1,0,1,0,1,1,0,1,1,1,1,1,1,0,0,1,0,1,0,1,0,0,1,1,1,1,1,1,1,0,0,1,0,1,0,1,0,0,1,1,1,1,1,1,1,0,0,1,0,1,0,1,0,0,1][j.val]!
  zeroRow := fun j=>⟨#[1,2,3,4,8,12,16,17,22,24,32,34,43,44,48,51,52][j.val]!,by fin_cases j <;> decide⟩
  pivots := {0,1,2,3,4,5,6,7,9,10,11,12,15,16,17,18,19}
  red := fun a i=>if (#[17472,17473,17474,17480,17488,17408,16448,17479,0,54481,17537,34951,91490,0,0,18498,17528,91176,24672,17936,0,0][a.val]!:Nat).testBit i.val then 1 else 0
  free := ⟨fun i=>⟨#[8,13,14,20,21][i.val]!,by fin_cases i <;> decide⟩, by decide⟩
  hits := fun j=>⟨#[16,0,0,0,0,17,28,29,0,30,18,28,0,31,30,17,0,0,20,4,24,25,0,17,0,14,22,8,8,7,18,13,0,4,0,20,8,13,4,17,24,18,26,0,0,11,14,21,0,20,4,0,0,21,8,13,8,18,14,4,24,3,18,25][j.val]!,by
    have b : ∀ i:Fin 64,#[16,0,0,0,0,17,28,29,0,30,18,28,0,31,30,17,0,0,20,4,24,25,0,17,0,14,22,8,8,7,18,13,0,4,0,20,8,13,4,17,24,18,26,0,0,11,14,21,0,20,4,0,0,21,8,13,8,18,14,4,24,3,18,25][i.val]!<32 := by decide
    exact b j⟩

theorem rows : ∀ a∈data.pivots,∀ j∈data.pivots,
      (∑ i,data.red a i*data.rows i j)=(if a=j then 1 else 0) :=by decide +kernel
theorem free : Finset.univ.image data.free=Finset.univ \ data.pivots :=by decide
theorem zero : ∀ i:Fin 17,(data.zeroRow i).val≠0 ∧ data.heights (data.zeroRow i)=0 :=by decide
theorem shape : (∀ x:Fin 64,data.heights x≤6 ∧ data.heights x%2=0 ∧ data.quadratic x≤1 ∧
    (data.heights x=6→data.quadratic x=1)) ∧ (∑ i:Fin 63,(data.heights i.succ)^2)=288 :=by decide +kernel
theorem count4 : ((Finset.univ:Finset (Fin 63)).filter (fun j=>data.heights j.succ=4)).card=
    9 :=by decide
theorem bit0 : ∀ x:Fin 64,data.bit 0 x=0 :=by decide
theorem plus0 : plus5 0 0=0 :=by decide

end Binary57.NineZero.M0
