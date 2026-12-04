import Binary57.ScalarFamily
namespace Binary57.LocalPrices.FamilyFifteen01
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 10 6 where
  h := 7
  height := fun i=>#[0,0,0,5,2,1,1,2,3,2,2,3,0,3,3,0,1,2,2,1,0,1,1,0,1,2,2,1,0,1,1,4,1,4,4,1,2,1,1,2,3,2,2,3,4,3,3,0,1,2,2,1,4,1,1,0,5,2,2,1,0,1,1,4][i.val]!
  bit := fun i=>#[0,0,0,1,0,1,1,1,0,1,1,1,1,1,1,0,0,1,1,1,1,1,1,0,1,1,1,0,1,0,0,0,1,1,1,0,0,1,1,1,0,1,1,1,0,0,0,1,0,1,1,1,0,0,0,1,0,0,0,1,1,0,0,0][i.val]!
  side := 1
  basis := fun i=>pt (#[3,5,8,16,32][i.val]!)
  step := pt 1
  zeroRows := fun i=>fun j=>if (#[0,1,6,7,10,11,14,23,27,30][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,7,9,14}
  red := fun i j=>if (#[1,3,85,80,68,1000,51,60,0,712,0,0,0,0,424,0][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[8,10,11,12,13,15][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[448,1032,2064,4128,8220,49664][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,448,1032,1480,2064,2512,3096,3544,4128,4576,5160,5608,6192,6640,7224,7672,8220,8668,9236,9684,10252,10700,11268,11716,12348,12796,13364,13812,14380,14828,15396,15844,49664,50112,50696,51144,51728,52176,52760,53208,53792,54240,54824,55272,55856,56304,56888,57336,57884,58332,58900,59348,59916,60364,60932,61380,62012,62460,63028,63476,64044,64492,65060,65508]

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
def denote (c:Word 6):Nat := #[0,448,1032,1480,2064,2512,3096,3544,4128,4576,5160,5608,6192,6640,7224,7672,8220,8668,9236,9684,10252,10700,11268,11716,12348,12796,13364,13812,14380,14828,15396,15844,49664,50112,50696,51144,51728,52176,52760,53208,53792,54240,54824,55272,55856,56304,56888,57336,57884,58332,58900,59348,59916,60364,60932,61380,62012,62460,63028,63476,64044,64492,65060,65508][coeffIndex c]!
theorem allMasks : ∀ c:Word 6,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.FamilyFifteen01
