import Binary57.ScalarFamily
namespace Binary57.LocalPrices.FamilyFifteen02
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 10 6 where
  h := 7
  height := fun i=>#[0,0,1,4,4,3,2,1,5,2,3,0,0,1,0,1,3,2,1,4,2,1,2,1,1,2,1,2,0,1,2,3,3,2,1,4,2,1,2,1,1,2,1,2,0,1,2,3,1,4,5,0,0,3,2,1,1,2,3,0,4,1,0,1][i.val]!
  bit := fun i=>#[0,0,0,1,0,0,0,1,0,0,0,1,1,1,1,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,1,1,1,0,1,1,1,0,1,1,1,0,0,0,0,1][i.val]!
  side := 1
  basis := fun i=>pt (#[2,5,8,16,32][i.val]!)
  step := pt 1
  zeroRows := fun i=>fun j=>if (#[0,5,6,7,14,22,25,26,29,31][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,7,8,11}
  red := fun i j=>if (#[1,323,177,180,798,36,187,500,568,0,0,778,0,0,0,0][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[9,10,12,13,14,15][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[768,1224,6192,8286,16494,33228][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,768,1224,1992,6192,6960,7416,8184,8286,9054,9366,10134,14446,15214,15526,16294,16494,17262,17574,18342,22622,23390,23702,24470,24624,25392,25848,26616,30720,31488,31944,32712,33228,33484,34052,34308,39420,39676,40244,40500,41362,41618,42330,42586,47522,47778,48490,48746,49570,49826,50538,50794,55698,55954,56666,56922,57852,58108,58676,58932,63948,64204,64772,65028]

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
def denote (c:Word 6):Nat := #[0,768,1224,1992,6192,6960,7416,8184,8286,9054,9366,10134,14446,15214,15526,16294,16494,17262,17574,18342,22622,23390,23702,24470,24624,25392,25848,26616,30720,31488,31944,32712,33228,33484,34052,34308,39420,39676,40244,40500,41362,41618,42330,42586,47522,47778,48490,48746,49570,49826,50538,50794,55698,55954,56666,56922,57852,58108,58676,58932,63948,64204,64772,65028][coeffIndex c]!
theorem allMasks : ∀ c:Word 6,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.FamilyFifteen02
