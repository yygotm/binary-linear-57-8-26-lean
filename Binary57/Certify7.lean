import Binary57.MaskMeaning
import Binary57.Scheme7
import Binary57.CostGroup7Audit
namespace Binary57.Cost
set_option maxRecDepth 32768
theorem nodes7 : scheme7.forced.all (fun e => e.1<64 && mandated 46 e.1 weightsG7 && Nat.testBit 30066021654 e.1 == wantedBit 46 e.1)=true := by decide +kernel
theorem certified7 {q : Nat} (quad : QuadraticMask q)
    (restr : ∀ x<64,mandated 46 x weightsG7=true → q.testBit x=wantedBit 46 x)
    (budget : viable 46 q weightsG7=true) :
    ∃ rows,check 46 q weightsG7 rows=true := by
  have h := complete_chart scheme7 46 weightsG7 30066021654 _ interp7 nodes7 fixed7 cover7 quad restr budget
  obtain ⟨e,he,eq⟩ := List.mem_map.mp h
  exact ⟨e.2,eq ▸ List.all_eq_true.mp verifiedG7 _ he⟩
end Binary57.Cost
