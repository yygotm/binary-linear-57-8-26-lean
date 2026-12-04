import Binary57.MaskMeaning
import Binary57.Scheme8
import Binary57.CostGroup8Audit
namespace Binary57.Cost
set_option maxRecDepth 32768
theorem nodes8 : scheme8.forced.all (fun e => e.1<64 && mandated 46 e.1 weightsG8 && Nat.testBit 81621484855 e.1 == wantedBit 46 e.1)=true := by decide +kernel
theorem certified8 {q : Nat} (quad : QuadraticMask q)
    (restr : ∀ x<64,mandated 46 x weightsG8=true → q.testBit x=wantedBit 46 x)
    (budget : viable 46 q weightsG8=true) :
    ∃ rows,check 46 q weightsG8 rows=true := by
  have h := complete_chart scheme8 46 weightsG8 81621484855 _ interp8 nodes8 fixed8 cover8 quad restr budget
  obtain ⟨e,he,eq⟩ := List.mem_map.mp h
  exact ⟨e.2,eq ▸ List.all_eq_true.mp verifiedG8 _ he⟩
end Binary57.Cost
