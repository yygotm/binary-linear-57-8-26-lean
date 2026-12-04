import Binary57.MaskMeaning
import Binary57.Scheme2
import Binary57.CostGroup2Audit
namespace Binary57.Cost
set_option maxRecDepth 32768
theorem nodes2 : scheme2.forced.all (fun e => e.1<64 && mandated 48 e.1 weightsG2 && Nat.testBit 282578800148862 e.1 == wantedBit 48 e.1)=true := by decide +kernel
theorem certified2 {q : Nat} (quad : QuadraticMask q)
    (restr : ∀ x<64,mandated 48 x weightsG2=true → q.testBit x=wantedBit 48 x)
    (budget : viable 48 q weightsG2=true) :
    ∃ rows,check 48 q weightsG2 rows=true := by
  have h := complete_chart scheme2 48 weightsG2 282578800148862 _ interp2 nodes2 fixed2 cover2 quad restr budget
  obtain ⟨e,he,eq⟩ := List.mem_map.mp h
  exact ⟨e.2,eq ▸ List.all_eq_true.mp verifiedG2 _ he⟩
end Binary57.Cost
