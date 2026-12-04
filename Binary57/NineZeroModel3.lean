import Binary57.NineZeroPrice
namespace Binary57.NineZero.M3
open Binary57.LocalPrices.EvenAux
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000


def data : Data where
  heights := fun j=>#[0,6,2,4,2,0,0,2,2,0,0,2,2,0,0,2,0,4,0,0,2,2,2,2,2,2,2,2,2,2,2,2,0,4,0,0,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,0,2,0,4,2,2,0,4,2,2,0,4,2][j.val]!
  quadratic := fun j=>#[0,1,1,1,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1][j.val]!
  zeroRow := fun j=>⟨#[5,6,9,10,13,14,16,18,19,32,34,35,48,51,53,57,61][j.val]!,by fin_cases j <;> decide⟩
  pivots := {0,1,2,3,4,5,6,7,8,9,10,11,14,15,17,19,21}
  red := fun a i=>if (#[122261,122240,122303,40,34,122325,122773,15231,60,51,124799,125695,0,0,122239,121791,0,98324,0,81937,0,118741][a.val]!:Nat).testBit i.val then 1 else 0
  free := ⟨fun i=>⟨#[12,13,16,18,20][i.val]!,by fin_cases i <;> decide⟩, by decide⟩
  hits := fun j=>⟨#[0,4,4,0,5,0,0,5,6,0,0,6,7,0,0,7,0,0,0,0,13,12,12,13,22,20,20,22,31,28,28,31,0,0,0,0,13,12,12,13,22,20,20,22,31,28,28,31,0,4,4,0,5,0,0,5,6,0,0,6,7,0,0,7][j.val]!,by
    have b : ∀ i:Fin 64,#[0,4,4,0,5,0,0,5,6,0,0,6,7,0,0,7,0,0,0,0,13,12,12,13,22,20,20,22,31,28,28,31,0,0,0,0,13,12,12,13,22,20,20,22,31,28,28,31,0,4,4,0,5,0,0,5,6,0,0,6,7,0,0,7][i.val]!<32 := by decide
    exact b j⟩

theorem rows : ∀ a∈data.pivots,∀ j∈data.pivots,
      (∑ i,data.red a i*data.rows i j)=(if a=j then 1 else 0) :=by decide +kernel
theorem free : Finset.univ.image data.free=Finset.univ \ data.pivots :=by decide
theorem zero : ∀ i:Fin 17,(data.zeroRow i).val≠0 ∧ data.heights (data.zeroRow i)=0 :=by decide
theorem shape : (∀ x:Fin 64,data.heights x≤6 ∧ data.heights x%2=0 ∧ data.quadratic x≤1 ∧
    (data.heights x=6→data.quadratic x=1)) ∧ (∑ i:Fin 63,(data.heights i.succ)^2)=288 :=by decide +kernel
theorem count4 : ((Finset.univ:Finset (Fin 63)).filter (fun j=>data.heights j.succ=4)).card=
    6 :=by decide
theorem bit0 : ∀ x:Fin 64,data.bit 0 x=0 :=by decide
theorem plus0 : plus5 0 0=0 :=by decide

end Binary57.NineZero.M3
