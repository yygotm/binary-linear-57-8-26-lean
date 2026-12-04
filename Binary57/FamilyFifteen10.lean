import Binary57.ScalarFamily
namespace Binary57.LocalPrices.FamilyFifteen10
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 11 5 where
  h := 7
  height := fun i=>#[0,3,1,1,1,3,1,1,1,3,1,1,3,1,3,3,0,6,4,4,0,2,0,4,0,2,4,0,2,4,2,2,1,3,1,1,1,3,1,1,1,3,1,1,3,1,3,3,2,0,2,2,2,0,2,2,2,0,2,2,0,2,0,0][i.val]!
  bit := fun i=>#[0,0,1,1,1,0,1,0,1,0,0,1,1,1,1,1,0,0,1,1,1,0,1,0,1,0,0,1,1,1,1,1,1,1,0,0,0,1,0,1,0,1,1,0,0,0,0,0,0,0,1,1,1,0,1,0,1,0,0,1,1,1,1,1][i.val]!
  side := 1
  basis := fun i=>pt (#[1,2,4,8,32][i.val]!)
  step := pt 16
  zeroRows := fun i=>fun j=>if (#[0,4,6,8,11,17,21,25,28,30,31][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,7,8,9,11}
  red := fun i j=>if (#[1,1105,6,3,9,267,2016,99,169,1403,0,774,0,0,0,0][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[10,12,13,14,15][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[1542,6658,8290,17056,33058][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,1542,6658,7172,8290,9828,14944,15462,17056,17574,22690,24228,25282,25796,30912,32454,33058,34596,39712,40230,41280,42822,47938,48452,50050,50564,55680,57222,58336,58854,63970,65508]

theorem indep : ∀ p,data.sliceMap p=0→p=0 := by decide +kernel
theorem zeroRows : ∀ i,data.sliceMap (data.zeroRows i,data.side)≠0 ∧
    data.mass (data.sliceMap (data.zeroRows i,data.side))=0 := by decide +kernel
theorem parityEven : ∀ x:Word 5,(data.mass (data.sliceMap (x,data.side)):F)=0 := by decide +kernel
theorem parityOdd : ∀ x:Word 5,data.sliceMap (x,data.side+1)≠0→
    (data.mass (data.sliceMap (x,data.side+1)):F)=1 := by decide +kernel
theorem pivots : ∀ a∈data.pivots,∀ j∈data.pivots,
    (∑ i,data.red a i*data.row i j)=(if a=j then 1 else 0) := by decide +kernel
theorem free : Finset.univ.image data.free=Finset.univ \ data.pivots := by decide
theorem expand : ∀ i j,data.expand i j=
    if i∈data.pivots then ∑ t,data.red i t*data.row t (data.free j) else if data.free j=i then 1 else 0 := by decide +kernel

def coeffIndex (c:Word 5):Nat := ∑ j:Fin 5,(c j).val*2^j.val
def denote (c:Word 5):Nat := #[0,1542,6658,7172,8290,9828,14944,15462,17056,17574,22690,24228,25282,25796,30912,32454,33058,34596,39712,40230,41280,42822,47938,48452,50050,50564,55680,57222,58336,58854,63970,65508][coeffIndex c]!
theorem allMasks : ∀ c:Word 5,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.FamilyFifteen10
