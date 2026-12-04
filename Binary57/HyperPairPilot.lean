import Binary57.HyperIncidence
namespace Binary57.HyperPlanes
open Binary58 BinaryBasics CodeArithmetic Symplectic Chart Cost
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def pairOK (a:Fin 64) : Prop := ∀ b:Fin 64,
  a≠0 → b≠0 → a≠b → planeModel false (unpack a.val)=0 → planeModel false (unpack b.val)=0 →
  stdPair 3 0 (unpack a.val) (unpack b.val)=0 → 2≤((pencils a)∩(pencils b)).card
instance (a:Fin 64) : Decidable (pairOK a) := inferInstanceAs (Decidable (∀ b:Fin 64,_))
theorem pair_pilot : pairOK 1 := by decide +kernel
end Binary57.HyperPlanes
