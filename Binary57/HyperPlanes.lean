import Binary57.PlaneNormal
import Binary57.MaskMeaning
namespace Binary57.HyperPlanes
open Binary58 BinaryBasics CodeArithmetic Chart Symplectic Cost
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def basisTable : Array (Array Nat) := #[#[0,1,4,16],#[0,1,4,32],#[0,1,8,16],#[0,1,8,32],#[0,1,20,40],#[0,1,24,36],#[0,2,4,16],#[0,2,4,32],#[0,2,8,16],#[0,2,8,32],#[0,2,20,40],#[0,2,24,36],#[0,4,17,34],#[0,4,18,33],#[0,5,10,16],#[0,5,10,32],#[0,5,17,42],#[0,5,26,33],#[0,6,9,16],#[0,6,9,32],#[0,6,18,41],#[0,6,25,34],#[0,8,17,34],#[0,8,18,33],#[0,9,17,38],#[0,9,22,33],#[0,10,18,37],#[0,10,21,34],#[0,15,21,38],#[0,15,22,37]]
def planeMask : Array Nat := #[3342387,219043332147,50529027,3311419785987,3458767812358569987,3458764720029302787,5570645,365072220245,84215045,5519032976645,5764613020597616645,5764607866715504645,38280888892653585,38280742865993745,2216789025,145277268821025,5188291906266857505,5188146850254815265,2185331265,143215684518465,2882446698030039105,2882303849597501505,578716967377174785,578714759797670145,4647855827829522945,4647715925699592705,2342012681177007105,2341872925073736705,1155175778390933505,1155177839943778305]
def pack6 (x:Word 6) := ∑ i,(x i).val*2^i.val
def cube6 : Fin 64 ≃ Word 6 where
  toFun i := unpack i.val
  invFun x := ⟨pack6 x,(by decide +kernel : ∀ x:Word 6,pack6 x<64) x⟩
  left_inv i := Fin.ext ((by decide +kernel : ∀ i:Fin 64,pack6 (unpack i.val)=i.val) i)
  right_inv := by decide +kernel
def row (i:Fin 30) (j:Fin 3) : Word 6 := unpack ((basisTable[i.val]!)[j.val+1]!)
def gen (i:Fin 30) : Word 3 →ₗ[F] Word 6 := ∑ j,(LinearMap.proj j).smulRight (row i j)
def hit (i:Fin 30) (x:Word 6) : Bool := (planeMask[i.val]!).testBit (pack6 x)
def hits (i:Fin 30) (p:Fin 64) : Bool := (planeMask[i.val]!).testBit p.val
def rawGen (i:Fin 30) (x:Word 3) : Word 6 := ∑ j,x j • row i j
theorem gen_eq (i:Fin 30) (x:Word 3) : gen i x=rawGen i x := by simp [gen,rawGen,LinearMap.sum_apply,LinearMap.smulRight_apply]
def planeOK (i:Fin 30) : Prop :=
  (∀ u:Word 3,planeModel false (rawGen i u)=0 ∧ (rawGen i u=0 → u=0)) ∧
  (∀ x:Fin 64,hits i x=true → ∀ j:Fin 3,stdPair 3 0 (row i j) (unpack x.val)=0)
instance (i:Fin 30) : Decidable (planeOK i) := inferInstanceAs (Decidable (_ ∧ _))

theorem first_plane : planeOK 0 := by decide +kernel

end Binary57.HyperPlanes
