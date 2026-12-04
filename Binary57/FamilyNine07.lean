import Binary57.ScalarFamily
namespace Binary57.LocalPrices.FamilyNine07
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 12 4 where
  h := 4
  height := fun i=>#[0,1,0,5,1,2,1,2,0,1,2,3,1,2,3,0,1,4,1,4,2,1,2,1,1,0,3,2,2,1,0,3,0,1,4,5,1,2,1,2,2,3,0,1,3,0,1,2,3,2,3,2,0,3,0,3,1,0,3,2,2,1,0,3][i.val]!
  bit := fun i=>#[0,0,0,0,0,1,0,1,0,0,1,1,0,1,1,0,1,1,1,1,1,0,1,0,1,1,0,0,1,0,0,1,1,1,1,1,1,0,1,0,1,1,0,0,1,0,0,1,1,1,1,1,1,0,1,0,1,1,0,0,1,0,0,1][i.val]!
  side := 0
  basis := fun i=>pt (#[2,5,8,17,32][i.val]!)
  step := pt 1
  zeroRows := fun i=>fun j=>if (#[1,4,7,12,15,16,21,22,26,27,28,31][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,7,8,9,10,11}
  red := fun i j=>if (#[1064,1065,1755,1066,10,1032,3294,3195,2031,3096,593,2033,0,0,0,0][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[12,13,14,15][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[8064,9236,19887,36139][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,8064,9236,15252,19887,21039,27067,30267,36139,37547,43327,46783,49284,57092,58512,64272]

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
def denote (c:Word 4):Nat := #[0,8064,9236,15252,19887,21039,27067,30267,36139,37547,43327,46783,49284,57092,58512,64272][coeffIndex c]!
theorem allMasks : ∀ c:Word 4,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.FamilyNine07
