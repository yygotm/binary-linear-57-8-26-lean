import Binary57.PentagonScalar
namespace Binary57.PentagonModel
open BinaryBasics CodeArithmetic PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def take (x:Word 6):Word 5:=fun i=>x i.castSucc
def scalar (c:Word 5) (x:Word 6):F:=dot (reducedFeat (take x)) c
def base (c:Word 5) (x:Word 6):ℤ :=
  if v x=2 ∨ v x=4 then (scalar c x).val*(v x-1) else 0
def cut (z:Word 6) := Finset.univ.filter (fun x=>p z x=1)
def fourZero (c:Word 5) := Finset.univ.filter (fun x=>v x=4 ∧ scalar c x=0)
def cost (c:Word 5):ℤ:=∑ x:Word 6,base c x
def mismatch (c:Word 5) (z:Word 6):Prop :=
  (∑ x∈cut z,(v x)^2)/4 % 4 ≠ (∑ x∈cut z,base c x)%4

instance (c:Word 5) (z:Word 6):Decidable (mismatch c z) :=
  inferInstanceAs (Decidable (_ ≠ (_:ℤ)))
def pin:Word 6:=pt 31
def axes (i:Fin 6):Word 6:=Isotropic.unit 6 i

theorem even_section : ∀ x:Word 6,v x=2 ∨ v x=4→sectionL (take x)=x := by decide +kernel
theorem cut_odd : ∀ x:Word 6,v x=3→p pin x=1 := by decide +kernel
theorem origin : v 0=0 := by decide

theorem rows20 : ∀ c:Word 5,scalar c 0=0→cost c≤12→
    (cost c=0 ∧ ∀ x:Word 6,scalar c x=0) ∨ cost c=12 := by decide +kernel
theorem rows16 : ∀ c:Word 5,scalar c 0=1→cost c≤19→
    ((cost c=11 ∨ cost c=15) ∧ 3≤(fourZero c).card) ∨ cost c=19 := by decide +kernel
theorem syndrome20 : ∀ c:Word 5,scalar c 0=0→cost c≤12→
    ¬mismatch c pin ∧ ∃ i:Fin 6,mismatch c (axes i) := by decide +kernel
theorem syndrome16 : ∀ c:Word 5,scalar c 0=1→cost c≤19→
    ¬mismatch c pin ∧ ((cost c=11 ∨ cost c=19)→∃ i:Fin 6,mismatch c (axes i)) := by decide +kernel
end Binary57.PentagonModel
