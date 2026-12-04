import Binary57.ScalarFamily
namespace Binary57.LocalPrices.ScalarFamilyPilot
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 10 6 where
  h := 4
  height := fun i=>#[0,2,2,0,2,2,2,2,2,2,2,2,0,2,2,0,1,3,3,1,1,1,1,1,1,1,1,1,1,3,3,5,1,1,1,1,3,1,1,3,3,1,1,3,1,1,1,5,0,4,4,0,4,2,2,0,4,2,2,0,0,0,0,4][i.val]!
  bit := fun i=>#[0,0,0,1,0,0,0,1,0,0,0,1,1,1,1,0,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,1,1,1,0,1,1,1,0,1,1,1,0,0,0,0,1][i.val]!
  side := 0
  basis := fun i=>pt (#[1,2,4,8,48][i.val]!)
  step := pt 16
  zeroRows := fun i=>fun j=>if (#[3,12,15,16,19,23,27,28,29,30][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,7,9,13}
  red := fun i j=>if (#[138,414,640,189,80,130,917,141,0,147,0,0,0,101,0,0][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[8,10,11,12,14,15][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[408,1158,2206,4614,25313,41721][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,408,1158,1310,2206,2310,3096,3456,4614,5022,5760,5912,6808,6912,7710,8070,25313,25465,26215,26623,27263,27623,28409,28513,28903,29055,29793,30201,30841,31201,31999,32103,41721,41825,42623,42983,43623,44031,44769,44921,45311,45415,46201,46561,47201,47609,48359,48511,49176,49536,50334,50438,51334,51486,52224,52632,53790,54150,54936,55040,55936,56088,56838,57246]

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
def denote (c:Word 6):Nat := #[0,408,1158,1310,2206,2310,3096,3456,4614,5022,5760,5912,6808,6912,7710,8070,25313,25465,26215,26623,27263,27623,28409,28513,28903,29055,29793,30201,30841,31201,31999,32103,41721,41825,42623,42983,43623,44031,44769,44921,45311,45415,46201,46561,47201,47609,48359,48511,49176,49536,50334,50438,51334,51486,52224,52632,53790,54150,54936,55040,55936,56088,56838,57246][coeffIndex c]!
theorem allMasks : ∀ c:Word 6,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.ScalarFamilyPilot
