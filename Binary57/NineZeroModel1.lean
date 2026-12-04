import Binary57.NineZeroPrice
namespace Binary57.NineZero.M1
open Binary57.LocalPrices.EvenAux
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000


def data : Data where
  heights := fun j=>#[0,0,0,0,0,2,4,2,2,4,0,2,0,4,2,2,0,0,2,2,2,4,0,2,2,4,2,0,2,2,2,2,0,2,0,2,2,2,2,2,2,2,4,0,2,4,0,2,0,2,2,0,0,4,2,2,2,2,2,2,4,2,0,2][j.val]!
  quadratic := fun j=>#[0,0,0,0,0,0,1,1,0,1,0,1,0,1,1,0,1,1,1,1,1,1,0,0,1,0,1,0,1,0,0,1,1,1,1,1,1,1,0,0,1,0,1,0,1,0,0,1,1,1,1,1,1,1,0,0,1,0,1,0,1,0,0,1][j.val]!
  zeroRow := fun j=>⟨#[1,2,3,4,10,12,16,17,22,27,32,34,43,46,48,51,52][j.val]!,by fin_cases j <;> decide⟩
  pivots := {0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,19}
  red := fun a i=>if (#[17472,17473,17474,17480,40,17408,16448,17479,0,129483,17537,123359,27738,58,92504,18498,0,66632,0,37380,0,0][a.val]!:Nat).testBit i.val then 1 else 0
  free := ⟨fun i=>⟨#[8,16,18,20,21][i.val]!,by fin_cases i <;> decide⟩, by decide⟩
  hits := fun j=>⟨#[16,0,0,0,0,17,14,15,18,16,0,18,0,3,12,31,0,0,26,10,4,5,0,17,26,8,2,0,28,15,26,25,0,10,0,26,20,31,10,17,10,18,8,0,28,5,0,9,0,26,10,0,0,27,20,31,18,26,26,2,16,25,6,31][j.val]!,by
    have b : ∀ i:Fin 64,#[16,0,0,0,0,17,14,15,18,16,0,18,0,3,12,31,0,0,26,10,4,5,0,17,26,8,2,0,28,15,26,25,0,10,0,26,20,31,10,17,10,18,8,0,28,5,0,9,0,26,10,0,0,27,20,31,18,26,26,2,16,25,6,31][i.val]!<32 := by decide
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

end Binary57.NineZero.M1
