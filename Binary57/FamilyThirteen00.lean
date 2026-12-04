import Binary57.ScalarFamily
namespace Binary57.LocalPrices.FamilyThirteen00
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 10 6 where
  h := 6
  height := fun i=>#[0,1,1,4,4,1,3,0,4,3,1,0,0,1,1,2,2,1,1,4,2,3,1,2,2,1,3,2,0,1,1,2,2,1,1,4,2,3,1,2,2,1,3,2,0,1,1,2,2,5,5,0,0,1,3,0,0,3,1,0,4,1,1,2][i.val]!
  bit := fun i=>#[0,0,0,1,0,0,0,1,0,0,0,1,1,1,1,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,1,1,1,0,1,1,1,0,1,1,1,0,0,0,0,1][i.val]!
  side := 0
  basis := fun i=>pt (#[3,4,8,16,32][i.val]!)
  step := pt 1
  zeroRows := fun i=>fun j=>if (#[3,5,6,14,22,25,26,27,28,29][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,7,8,11}
  red := fun i j=>if (#[967,485,927,92,655,20,444,636,153,0,0,643,0,0,0,0][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[9,10,12,13,14,15][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[768,1231,6192,10510,18750,33228][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,768,1231,1999,6192,6960,7423,8191,10510,10766,11713,11969,12606,12862,13809,14065,18750,19006,19953,20209,20750,21006,21953,22209,24624,25392,25855,26623,30720,31488,31951,32719,33228,33484,34051,34307,39420,39676,40243,40499,43202,43970,44045,44813,45298,46066,46141,46909,51442,52210,52285,53053,53442,54210,54285,55053,57852,58108,58675,58931,63948,64204,64771,65027]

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

def coeffIndex (c:Word 6):Nat := ∑ j:Fin 6,(c j).val*2^j.val
def denote (c:Word 6):Nat := #[0,768,1231,1999,6192,6960,7423,8191,10510,10766,11713,11969,12606,12862,13809,14065,18750,19006,19953,20209,20750,21006,21953,22209,24624,25392,25855,26623,30720,31488,31951,32719,33228,33484,34051,34307,39420,39676,40243,40499,43202,43970,44045,44813,45298,46066,46141,46909,51442,52210,52285,53053,53442,54210,54285,55053,57852,58108,58675,58931,63948,64204,64771,65027][coeffIndex c]!
theorem allMasks : ∀ c:Word 6,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.FamilyThirteen00
