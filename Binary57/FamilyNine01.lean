import Binary57.ScalarFamily
namespace Binary57.LocalPrices.FamilyNine01
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 10 6 where
  h := 4
  height := fun i=>#[0,1,0,3,1,2,1,4,0,1,2,5,3,4,5,0,4,1,2,1,1,2,3,2,2,3,2,1,1,2,1,0,4,1,2,1,1,2,3,2,2,3,2,1,1,2,1,0,0,1,0,3,1,2,1,0,0,1,2,1,3,0,1,4][i.val]!
  bit := fun i=>#[0,0,0,1,0,1,1,1,0,1,1,1,1,1,1,0,0,0,0,1,0,1,1,1,0,1,1,1,1,1,1,0,0,0,0,1,0,1,1,1,0,1,1,1,1,1,1,0,1,1,1,0,1,0,0,0,1,0,0,0,0,0,0,1][i.val]!
  side := 0
  basis := fun i=>pt (#[2,5,8,16,32][i.val]!)
  step := pt 1
  zeroRows := fun i=>fun j=>if (#[1,4,7,15,23,24,25,27,28,30][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,7,8,11}
  red := fun i j=>if (#[290,291,857,288,278,20,960,444,323,0,0,89,0,0,0,0][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[9,10,12,13,14,15][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[816,1220,6192,10527,18735,34964][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,816,1220,2036,6192,6912,7412,8132,10527,10799,11739,12011,12591,12831,13803,14043,18735,18975,19947,20187,20767,21039,21979,22251,24624,25344,25844,26564,30720,31536,31940,32756,34964,35748,35920,36704,37028,37780,37984,38736,41355,41659,42319,42623,47547,47755,48511,48719,49595,49803,50559,50767,55691,55995,56655,56959,59556,60308,60512,61264,61588,62372,62544,63328]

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
def denote (c:Word 6):Nat := #[0,816,1220,2036,6192,6912,7412,8132,10527,10799,11739,12011,12591,12831,13803,14043,18735,18975,19947,20187,20767,21039,21979,22251,24624,25344,25844,26564,30720,31536,31940,32756,34964,35748,35920,36704,37028,37780,37984,38736,41355,41659,42319,42623,47547,47755,48511,48719,49595,49803,50559,50767,55691,55995,56655,56959,59556,60308,60512,61264,61588,62372,62544,63328][coeffIndex c]!
theorem allMasks : ∀ c:Word 6,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.FamilyNine01
