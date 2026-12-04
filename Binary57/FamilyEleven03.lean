import Binary57.ScalarFamily
namespace Binary57.LocalPrices.FamilyEleven03
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 11 5 where
  h := 5
  height := fun i=>#[0,1,1,1,1,1,1,3,1,1,1,3,1,3,3,3,6,0,4,0,4,4,0,2,0,4,4,2,0,2,2,2,3,1,1,1,1,1,1,3,1,1,1,3,1,3,3,3,0,2,2,2,2,2,2,0,2,2,2,0,2,0,0,0][i.val]!
  bit := fun i=>#[0,0,1,0,1,1,0,1,0,1,1,1,0,1,1,1,0,0,1,0,1,1,0,1,0,1,1,1,0,1,1,1,1,1,0,1,0,0,1,0,1,0,0,0,1,0,0,0,0,0,1,0,1,1,0,1,0,1,1,1,0,1,1,1][i.val]!
  side := 1
  basis := fun i=>pt (#[1,2,4,8,32][i.val]!)
  step := pt 16
  zeroRows := fun i=>fun j=>if (#[1,3,6,8,12,16,23,27,29,30,31][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,7,8,10,11}
  red := fun i j=>if (#[1250,1251,977,24,1258,1218,978,951,646,0,1839,556,0,0,0,0][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[9,12,13,14,15][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[887,6263,11775,19780,36036][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,887,6263,6912,11775,11912,13704,14079,19780,20019,21811,22084,24763,25548,30924,31675,36036,36787,38067,38852,41275,41548,47436,47675,49536,49911,55799,55936,60543,61192,62472,63359]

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
def denote (c:Word 5):Nat := #[0,887,6263,6912,11775,11912,13704,14079,19780,20019,21811,22084,24763,25548,30924,31675,36036,36787,38067,38852,41275,41548,47436,47675,49536,49911,55799,55936,60543,61192,62472,63359][coeffIndex c]!
theorem allMasks : ∀ c:Word 5,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.FamilyEleven03
