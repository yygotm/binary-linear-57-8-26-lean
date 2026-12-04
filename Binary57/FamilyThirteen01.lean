import Binary57.ScalarFamily
namespace Binary57.LocalPrices.FamilyThirteen01
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 10 6 where
  h := 6
  height := fun i=>#[0,0,0,4,5,1,3,1,5,3,1,1,0,0,0,2,2,2,2,4,1,3,1,1,1,1,3,1,0,2,2,2,2,2,2,4,1,3,1,1,1,1,3,1,0,2,2,2,2,4,4,0,1,1,3,1,1,3,1,1,4,0,0,2][i.val]!
  bit := fun i=>#[0,0,0,1,0,0,0,1,0,0,0,1,1,1,1,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,1,1,1,0,1,1,1,0,1,1,1,0,0,0,0,1][i.val]!
  side := 0
  basis := fun i=>pt (#[1,2,12,16,32][i.val]!)
  step := pt 4
  zeroRows := fun i=>fun j=>if (#[1,2,4,5,6,12,20,27,29,30][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,7,8,11}
  red := fun i j=>if (#[22,23,20,18,36,68,1005,27,360,0,0,624,0,0,0,0][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[9,10,12,13,14,15][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[768,1231,6144,8272,16480,35136][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,768,1231,1999,6144,6912,7375,8143,8272,9040,9375,10143,14416,15184,15519,16287,16480,17248,17583,18351,22624,23392,23727,24495,24624,25392,25855,26623,30768,31536,31999,32767,35136,35392,36239,36495,37184,37440,38287,38543,43280,43536,44511,44767,45328,45584,46559,46815,51488,51744,52719,52975,53536,53792,54767,55023,59760,60016,60863,61119,61808,62064,62911,63167]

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
def denote (c:Word 6):Nat := #[0,768,1231,1999,6144,6912,7375,8143,8272,9040,9375,10143,14416,15184,15519,16287,16480,17248,17583,18351,22624,23392,23727,24495,24624,25392,25855,26623,30768,31536,31999,32767,35136,35392,36239,36495,37184,37440,38287,38543,43280,43536,44511,44767,45328,45584,46559,46815,51488,51744,52719,52975,53536,53792,54767,55023,59760,60016,60863,61119,61808,62064,62911,63167][coeffIndex c]!
theorem allMasks : ∀ c:Word 6,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.FamilyThirteen01
