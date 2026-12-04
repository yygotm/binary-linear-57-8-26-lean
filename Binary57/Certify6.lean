import Binary57.MaskMeaning
import Binary57.Scheme6
import Binary57.CostGroup6Audit
namespace Binary57.Cost
set_option maxRecDepth 32768
theorem nodes6 : scheme6.forced.all (fun e => e.1<64 && mandated 46 e.1 weightsG6 && Nat.testBit 81621485171 e.1 == wantedBit 46 e.1)=true := by decide +kernel
theorem certified6 {q : Nat} (quad : QuadraticMask q)
    (restr : ∀ x<64,mandated 46 x weightsG6=true → q.testBit x=wantedBit 46 x)
    (budget : viable 46 q weightsG6=true) :
    ∃ rows,check 46 q weightsG6 rows=true := by
  have h := complete_chart scheme6 46 weightsG6 81621485171 _ interp6 nodes6 fixed6 cover6 quad restr budget
  obtain ⟨e,he,eq⟩ := List.mem_map.mp h
  exact ⟨e.2,eq ▸ List.all_eq_true.mp verifiedG6 _ he⟩
end Binary57.Cost
