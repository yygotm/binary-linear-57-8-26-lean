import Binary57.ScalarFamily
namespace Binary57.LocalPrices.FamilyFifteen00
open BinaryBasics CodeArithmetic PairNormal
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3750000

 
def data : ScalarFamily 10 6 where
  h := 7
  height := fun i=>#[0,4,5,4,4,1,2,3,4,1,2,3,1,0,1,0,4,3,2,1,1,2,1,2,1,2,1,2,0,3,2,1,4,3,2,1,1,2,1,2,1,2,1,2,0,3,2,1,1,0,1,0,0,1,2,3,0,1,2,3,5,0,1,0][i.val]!
  bit := fun i=>#[0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,0,1,1,1][i.val]!
  side := 1
  basis := fun i=>pt (#[2,5,9,17,33][i.val]!)
  step := pt 1
  zeroRows := fun i=>fun j=>if (#[6,7,14,22,24,25,26,28,30,31][i.val]!:Nat).testBit j.val then 1 else 0
  pivots := {0,1,2,3,4,5,6,8,10,15}
  red := fun i j=>if (#[273,819,80,144,5,9,816,0,771,0,464,0,0,0,0,269][i.val]!:Nat).testBit j.val then 1 else 0
  free := ⟨fun i=>⟨#[7,9,11,12,13,14][i.val]!,by fin_cases i <;> decide⟩,by decide⟩
  expand := fun i j=>if (#[192,768,2069,4133,8217,16425][j.val]!:Nat).testBit i.val then 1 else 0
  masks := [0,192,768,960,2069,2261,2837,3029,4133,4325,4901,5093,6192,6384,6960,7152,8217,8409,8985,9177,10252,10444,11020,11212,12348,12540,13116,13308,14377,14569,15145,15337,16425,16617,17193,17385,18492,18684,19260,19452,20492,20684,21260,21452,22553,22745,23321,23513,24624,24816,25392,25584,26661,26853,27429,27621,28693,28885,29461,29653,30720,30912,31488,31680]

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
def denote (c:Word 6):Nat := #[0,192,768,960,2069,2261,2837,3029,4133,4325,4901,5093,6192,6384,6960,7152,8217,8409,8985,9177,10252,10444,11020,11212,12348,12540,13116,13308,14377,14569,15145,15337,16425,16617,17193,17385,18492,18684,19260,19452,20492,20684,21260,21452,22553,22745,23321,23513,24624,24816,25392,25584,26661,26853,27429,27621,28693,28885,29461,29653,30720,30912,31488,31680][coeffIndex c]!
theorem allMasks : ∀ c:Word 6,denote c∈data.masks ∧
    ∀ j:Fin 16,dot (data.expand j) c=mask16 (denote c) j := by decide +kernel

theorem verified : data.Valid :=
  ⟨indep,zeroRows,parityEven,parityOdd,pivots,free,expand,
    fun c=>⟨denote c,(allMasks c).1,(allMasks c).2⟩⟩
end Binary57.LocalPrices.FamilyFifteen00
