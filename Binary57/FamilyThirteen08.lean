import Binary57.ScalarFamily
namespace Binary57.LocalPrices.FamilyThirteen08
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 11 5 where
  h := 6
  height := fun i=>#[0,0,2,2,2,0,2,2,2,0,2,2,0,2,0,0,0,6,4,4,0,2,0,4,0,2,4,0,2,4,2,2,1,3,1,1,1,3,1,1,1,3,1,1,3,1,3,3,1,3,1,1,1,3,1,1,1,3,1,1,3,1,3,3][i.val]!
  bit := fun i=>#[0,0,1,1,1,0,1,0,1,0,0,1,1,1,1,1,1,1,0,0,0,1,0,1,0,1,1,0,0,0,0,0,0,0,1,1,1,0,1,0,1,0,0,1,1,1,1,1,0,0,1,1,1,0,1,0,1,0,0,1,1,1,1,1][i.val]!
  side := 0
  basis := fun i=>pt (#[1,2,4,8,16][i.val]!)
  step := pt 32
  zeroRows := fun i=>fun j=>if (#[1,5,9,12,14,15,16,20,22,24,27][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,7,8,9,11}
  red := fun i j=>if (#[648,649,384,192,576,712,63,195,581,1771,0,408,0,0,0,0][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[10,12,13,14,15][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[1540,6660,8291,17067,33075][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,1540,6660,7168,8291,9831,14951,15459,17067,17583,22703,24235,25288,25804,30924,32456,33075,34615,39735,40243,41296,42836,47956,48464,50072,50588,55708,57240,58363,58879,63999,65531]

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

def coeffIndex (c:Word 5):Nat := ∑ j:Fin 5,(c j).val*2^j.val
def denote (c:Word 5):Nat := #[0,1540,6660,7168,8291,9831,14951,15459,17067,17583,22703,24235,25288,25804,30924,32456,33075,34615,39735,40243,41296,42836,47956,48464,50072,50588,55708,57240,58363,58879,63999,65531][coeffIndex c]!
theorem allMasks : ∀ c:Word 5,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.FamilyThirteen08
