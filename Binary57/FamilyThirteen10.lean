import Binary57.ScalarFamily
namespace Binary57.LocalPrices.FamilyThirteen10
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 12 4 where
  h := 6
  height := fun i=>#[0,3,5,4,2,1,1,2,1,2,4,3,5,0,0,1,2,3,1,0,2,1,1,2,1,2,4,3,1,4,0,1,0,3,3,0,2,3,1,0,3,2,2,3,1,2,0,3,2,1,1,2,0,1,3,2,1,0,0,1,3,0,2,1][i.val]!
  bit := fun i=>#[0,1,0,1,0,0,1,1,1,1,1,1,0,1,1,0,0,1,0,1,0,0,1,1,1,1,1,1,0,1,1,0,0,1,0,1,0,0,1,1,1,1,1,1,0,1,1,0,1,0,1,0,1,1,0,0,0,0,0,0,1,0,0,1][i.val]!
  side := 0
  basis := fun i=>pt (#[3,4,9,16,32][i.val]!)
  step := pt 1
  zeroRows := fun i=>fun j=>if (#[6,7,9,15,16,17,19,23,26,28,29,30][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,7,8,9,10,11}
  red := fun i j=>if (#[2027,1865,3818,3398,3926,2043,3722,2496,4080,1913,1094,172,0,0,0,0][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[12,13,14,15][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[7229,12211,19505,34415][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,7229,12211,13198,19505,20492,25474,32703,34415,39506,43484,46561,51806,54883,58861,63952]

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

def coeffIndex (c:Word 4):Nat := ∑ j:Fin 4,(c j).val*2^j.val
def denote (c:Word 4):Nat := #[0,7229,12211,13198,19505,20492,25474,32703,34415,39506,43484,46561,51806,54883,58861,63952][coeffIndex c]!
theorem allMasks : ∀ c:Word 4,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.FamilyThirteen10
