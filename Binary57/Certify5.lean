import Binary57.MaskMeaning
import Binary57.Scheme5
import Binary57.CostGroup5Audit
namespace Binary57.Cost
set_option maxRecDepth 32768
theorem nodes5 : scheme5.forced.all (fun e => e.1<64 && mandated 48 e.1 weightsG5 && Nat.testBit 281479271747870 e.1 == wantedBit 48 e.1)=true := by decide +kernel
theorem certified5 {q : Nat} (quad : QuadraticMask q)
    (restr : ∀ x<64,mandated 48 x weightsG5=true → q.testBit x=wantedBit 48 x)
    (budget : viable 48 q weightsG5=true) :
    ∃ rows,check 48 q weightsG5 rows=true := by
  have h := complete_chart scheme5 48 weightsG5 281479271747870 _ interp5 nodes5 fixed5 cover5 quad restr budget
  obtain ⟨e,he,eq⟩ := List.mem_map.mp h
  exact ⟨e.2,eq ▸ List.all_eq_true.mp verifiedG5 _ he⟩
end Binary57.Cost
