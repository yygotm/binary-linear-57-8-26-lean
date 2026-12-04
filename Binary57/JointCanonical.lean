import Binary57.JointProfileClose
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart PairNormal Marks JointCheck
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r d:ℕ} {A:ScalarFamily r d}
 
def canonicalJoint (I:FamilyIndex A) (n b:Fin 3→ℕ) (e:Option Point):Model where
  marks:=2*A.h+1
  size:=n
  scalar:=fun g i=>⟨A.height i.succ,I.parity A (n g) (b g) i.succ,0,true⟩
  q:=fun i=>decide (A.bit i.succ=1)
  otherSingular:=fun i=>match e with
    | none=>false
    | some j=>decide (A.form (point i+point j)=0)
  chosen:=e

theorem canonical_joint_matches (I:FamilyIndex A) (n b:Fin 3→ℕ) (e:Option Point) (even:∀ g,2∣n g):
    ModelMatches I n b e (canonicalJoint I n b e) := by
  refine ⟨rfl,rfl,fun g=>⟨rfl,even g⟩,fun _ _=>⟨rfl,rfl,rfl,rfl⟩,fun i=>?_,fun i=>?_⟩
  · change (if decide (A.bit i.succ=1) then 1 else 0:F)=A.bit i.succ
    rcases Binary60.Low.bitCases (A.bit i.succ) with t|t <;> simp [t]
  · cases e <;> simp [canonicalJoint]

end Binary57.LocalPrices
