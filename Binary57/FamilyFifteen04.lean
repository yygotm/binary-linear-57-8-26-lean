import Binary57.ScalarFamily
namespace Binary57.LocalPrices.FamilyFifteen04
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 12 4 where
  h := 7
  height := fun i=>#[0,1,1,1,1,3,1,3,1,1,3,3,1,3,3,1,4,0,0,0,4,2,0,2,4,0,2,2,4,2,2,0,4,4,4,4,0,2,0,2,0,0,2,2,0,2,2,0,1,1,1,1,1,3,1,3,1,1,3,3,1,3,3,1][i.val]!
  bit := fun i=>#[0,1,1,1,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1][i.val]!
  side := 1
  basis := fun i=>pt (#[1,2,4,8,48][i.val]!)
  step := pt 16
  zeroRows := fun i=>fun j=>if (#[1,2,3,6,9,15,20,22,24,25,28,31][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,7,8,9,10,12}
  red := fun i j=>if (#[4088,4089,4090,1280,1088,2744,4095,63,1105,2216,1290,0,2608,0,0,0][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[11,13,14,15][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[2176,9695,21512,33552][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,2176,9695,11615,21512,23688,29143,31063,33552,35728,42703,44623,55064,57240,62151,64071]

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
def denote (c:Word 4):Nat := #[0,2176,9695,11615,21512,23688,29143,31063,33552,35728,42703,44623,55064,57240,62151,64071][coeffIndex c]!
theorem allMasks : ∀ c:Word 4,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.FamilyFifteen04
