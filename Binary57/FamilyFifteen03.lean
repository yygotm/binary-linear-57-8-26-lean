import Binary57.ScalarFamily
namespace Binary57.LocalPrices.FamilyFifteen03
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 10 6 where
  h := 7
  height := fun i=>#[0,4,1,4,2,1,2,1,1,2,3,0,2,3,4,1,3,2,1,0,2,1,4,3,1,2,5,2,4,1,0,1,5,0,1,0,2,1,2,1,3,0,1,2,0,1,2,3,1,0,3,2,0,3,2,1,1,2,1,2,4,1,0,1][i.val]!
  bit := fun i=>#[0,0,0,0,0,0,1,1,0,0,1,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,1,0,1,0,1,1,0,0,1,1,0,1,0,1,0,0,1,1,0,1,0,1,0,1,0,1,0,1,0,0,1][i.val]!
  side := 1
  basis := fun i=>pt (#[2,5,8,16,32][i.val]!)
  step := pt 1
  zeroRows := fun i=>fun j=>if (#[5,9,15,16,17,20,22,24,26,31][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,7,8,10}
  red := fun i j=>if (#[524,24,384,40,136,516,627,573,670,0,480,0,0,0,0,0][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[9,11,12,13,14,15][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[547,3140,4517,8256,16745,33009][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,547,3140,3687,4517,4998,7649,8130,8256,8803,11268,11815,12773,13254,15777,16258,16745,17226,19757,20238,20684,21231,23688,24235,24873,25354,28013,28494,28812,29359,31944,32491,33009,33490,36021,36502,37204,37751,40208,40755,41137,41618,44277,44758,45332,45879,48464,49011,49560,50107,52700,53247,53309,53790,56441,56922,57816,58363,60828,61375,61565,62046,64569,65050]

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
def denote (c:Word 6):Nat := #[0,547,3140,3687,4517,4998,7649,8130,8256,8803,11268,11815,12773,13254,15777,16258,16745,17226,19757,20238,20684,21231,23688,24235,24873,25354,28013,28494,28812,29359,31944,32491,33009,33490,36021,36502,37204,37751,40208,40755,41137,41618,44277,44758,45332,45879,48464,49011,49560,50107,52700,53247,53309,53790,56441,56922,57816,58363,60828,61375,61565,62046,64569,65050][coeffIndex c]!
theorem allMasks : ∀ c:Word 6,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.FamilyFifteen03
