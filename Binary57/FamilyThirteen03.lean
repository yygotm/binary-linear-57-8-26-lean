import Binary57.ScalarFamily
namespace Binary57.LocalPrices.FamilyThirteen03
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 12 4 where
  h := 6
  height := fun i=>#[0,4,0,2,2,2,0,4,0,0,4,0,4,2,0,2,2,0,0,2,2,2,4,4,4,4,0,0,0,2,0,2,3,1,1,3,3,3,1,1,1,1,1,1,1,3,1,3,3,1,1,3,3,3,1,1,1,1,1,1,1,3,1,3][i.val]!
  bit := fun i=>#[0,1,0,0,0,0,1,0,0,0,0,1,0,1,1,1,1,0,1,1,1,1,0,1,1,1,1,0,1,0,0,0,1,0,1,1,1,1,0,1,1,1,1,0,1,0,0,0,1,0,1,1,1,1,0,1,1,1,1,0,1,0,0,0][i.val]!
  side := 0
  basis := fun i=>pt (#[1,2,4,8,16][i.val]!)
  step := pt 32
  zeroRows := fun i=>fun j=>if (#[2,6,8,9,11,14,17,18,26,27,28,30][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,8,9,10,13,14}
  red := fun i j=>if (#[388,980,389,3462,384,129,413,0,984,657,3461,0,0,418,2209,0][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[7,11,12,15][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[128,2327,5418,58973][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,128,2327,2455,5418,5546,7229,7357,58973,59101,61258,61386,62327,62455,64096,64224]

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
def denote (c:Word 4):Nat := #[0,128,2327,2455,5418,5546,7229,7357,58973,59101,61258,61386,62327,62455,64096,64224][coeffIndex c]!
theorem allMasks : ∀ c:Word 4,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.FamilyThirteen03
