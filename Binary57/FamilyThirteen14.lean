import Binary57.ScalarFamily
namespace Binary57.LocalPrices.FamilyThirteen14
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 12 4 where
  h := 6
  height := fun i=>#[0,3,5,4,3,0,0,3,1,2,4,3,4,1,1,0,3,2,0,1,2,1,1,2,0,3,5,2,1,4,0,1,1,2,2,1,2,3,1,0,2,3,3,2,1,2,0,3,2,1,1,2,1,0,2,3,1,0,0,1,2,1,3,0][i.val]!
  bit := fun i=>#[0,1,0,1,0,0,1,1,1,1,1,1,0,1,1,0,0,1,0,1,0,0,1,1,1,1,1,1,0,1,1,0,0,1,0,1,0,0,1,1,1,1,1,1,0,1,1,0,1,0,1,0,1,1,0,0,0,0,0,0,1,0,0,1][i.val]!
  side := 0
  basis := fun i=>pt (#[3,5,9,17,33][i.val]!)
  step := pt 1
  zeroRows := fun i=>fun j=>if (#[2,3,7,9,12,15,19,23,26,28,29,31][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,8,9,10,14,15}
  red := fun i j=>if (#[4079,4035,4078,3112,983,2674,4032,0,1011,2608,3118,0,0,0,198,2212][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[7,11,12,13][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[207,2069,5912,9546][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,207,2069,2266,5912,6103,7949,8130,9546,9605,11615,11664,12882,12957,14919,14984]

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
def denote (c:Word 4):Nat := #[0,207,2069,2266,5912,6103,7949,8130,9546,9605,11615,11664,12882,12957,14919,14984][coeffIndex c]!
theorem allMasks : ∀ c:Word 4,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.FamilyThirteen14
