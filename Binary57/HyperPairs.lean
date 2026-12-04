import Binary57.HyperPairPilot
namespace Binary57.HyperPlanes
open Binary58 BinaryBasics CodeArithmetic Symplectic Chart Cost
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
theorem all_pairs (x:Fin 64) : pairOK x := by fin_cases x <;> decide +kernel
theorem common (x y:Word 6) (nx:x≠0) (ny:y≠0) (ne:x≠y) (qx:planeModel false x=0) (qy:planeModel false y=0)
    (orth:stdPair 3 0 x y=0) : 2≤(pencil x∩pencil y).card := by
  obtain ⟨a,rfl⟩:=cube6.surjective x; obtain ⟨b,rfl⟩:=cube6.surjective y
  unfold pencil; rw [cube6.symm_apply_apply,cube6.symm_apply_apply]
  exact all_pairs a b (fun z=>nx (z ▸ (by decide : cube6 0=0)))
    (fun z=>ny (z ▸ (by decide : cube6 0=0))) (fun z=>ne (congrArg cube6 z)) qx qy orth
end Binary57.HyperPlanes
