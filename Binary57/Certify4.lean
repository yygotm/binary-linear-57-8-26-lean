import Binary57.MaskMeaning
import Binary57.Scheme4
import Binary57.CostGroup4Audit
namespace Binary57.Cost
set_option maxRecDepth 32768
theorem nodes4 : scheme4.forced.all (fun e => e.1<64 && mandated 48 e.1 weightsG4 && Nat.testBit 282578800148822 e.1 == wantedBit 48 e.1)=true := by decide +kernel
theorem certified4 {q : Nat} (quad : QuadraticMask q)
    (restr : ∀ x<64,mandated 48 x weightsG4=true → q.testBit x=wantedBit 48 x)
    (budget : viable 48 q weightsG4=true) :
    ∃ rows,check 48 q weightsG4 rows=true := by
  have h := complete_chart scheme4 48 weightsG4 282578800148822 _ interp4 nodes4 fixed4 cover4 quad restr budget
  obtain ⟨e,he,eq⟩ := List.mem_map.mp h
  exact ⟨e.2,eq ▸ List.all_eq_true.mp verifiedG4 _ he⟩
end Binary57.Cost
