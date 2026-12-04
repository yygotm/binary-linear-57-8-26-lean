import Binary57.ScalarFamily
namespace Binary57.LocalPrices.FamilyFifteen13
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 12 4 where
  h := 7
  height := fun i=>#[0,1,4,4,3,1,2,0,3,1,4,2,5,1,2,2,1,1,0,0,3,1,2,0,3,1,4,2,1,5,2,2,3,1,2,0,3,3,2,2,1,1,2,2,1,3,2,0,1,3,0,2,1,1,0,0,3,3,0,0,3,1,0,2][i.val]!
  bit := fun i=>#[0,1,1,0,1,1,1,1,1,1,0,0,1,0,1,0,0,1,1,0,1,1,1,1,1,1,0,0,1,0,1,0,0,1,1,0,1,1,1,1,1,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,0,1,1,0,1,0,1][i.val]!
  side := 1
  basis := fun i=>pt (#[1,4,8,16,32][i.val]!)
  step := pt 2
  zeroRows := fun i=>fun j=>if (#[3,8,9,11,17,23,24,26,27,28,29,30][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,7,9,10,11,12}
  red := fun i j=>if (#[4091,6,469,576,4089,66,3625,2473,0,4015,2752,4080,3813,0,0,0][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[8,13,14,15][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[275,15065,16392,37604][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,275,15065,15306,16392,16667,31441,31682,37604,37879,43069,43310,53996,54271,59445,59686]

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
def denote (c:Word 4):Nat := #[0,275,15065,15306,16392,16667,31441,31682,37604,37879,43069,43310,53996,54271,59445,59686][coeffIndex c]!
theorem allMasks : ∀ c:Word 4,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.FamilyFifteen13
