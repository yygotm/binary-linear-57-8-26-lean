import Binary57.ScalarFamily
namespace Binary57.LocalPrices.FamilyThirteen02
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 10 6 where
  h := 6
  height := fun i=>#[0,4,0,4,3,1,1,1,1,1,3,1,2,2,4,2,2,2,2,0,1,1,5,3,1,3,5,1,4,2,0,0,4,0,2,0,1,1,3,1,3,1,1,1,0,2,2,2,2,0,2,2,1,3,1,1,1,1,1,3,4,0,0,2][i.val]!
  bit := fun i=>#[0,0,0,0,0,0,1,1,0,0,1,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,1,0,1,0,1,1,0,0,1,1,0,1,0,1,0,0,1,1,0,1,0,1,0,1,0,1,0,1,0,0,1][i.val]!
  side := 0
  basis := fun i=>pt (#[1,2,12,16,32][i.val]!)
  step := pt 4
  zeroRows := fun i=>fun j=>if (#[2,11,14,15,17,19,20,25,29,30][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,7,9,10}
  red := fun i j=>if (#[859,1017,858,287,144,516,874,159,0,694,394,0,0,0,0,0][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[8,11,12,13,14,15][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[479,2765,4133,8271,18031,32954][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,479,2765,2834,4133,4602,6888,6967,8271,8592,10882,11101,12394,12725,15015,15224,18031,18352,19618,19837,22090,22421,23687,23896,26144,26623,27885,27954,30213,30682,31944,32023,32954,33125,35447,35752,37023,37184,39506,39821,41205,41258,43576,44007,45264,45327,47645,48066,50901,50954,52248,52679,55024,55087,56381,56802,59034,59205,60503,60808,63167,63328,64626,64941]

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
def denote (c:Word 6):Nat := #[0,479,2765,2834,4133,4602,6888,6967,8271,8592,10882,11101,12394,12725,15015,15224,18031,18352,19618,19837,22090,22421,23687,23896,26144,26623,27885,27954,30213,30682,31944,32023,32954,33125,35447,35752,37023,37184,39506,39821,41205,41258,43576,44007,45264,45327,47645,48066,50901,50954,52248,52679,55024,55087,56381,56802,59034,59205,60503,60808,63167,63328,64626,64941][coeffIndex c]!
theorem allMasks : ∀ c:Word 6,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.FamilyThirteen02
