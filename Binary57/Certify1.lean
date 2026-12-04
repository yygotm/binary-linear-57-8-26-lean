import Binary57.MaskMeaning
import Binary57.Scheme1
namespace Binary57.Cost
set_option maxRecDepth 32768
theorem nodes1 : scheme1.forced.all (fun e => e.1<64 && mandated 48 e.1 weightsG1 && Nat.testBit 282647520678174 e.1 == wantedBit 48 e.1)=true := by decide +kernel
theorem certified1 {q : Nat} (quad : QuadraticMask q)
    (restr : ∀ x<64,mandated 48 x weightsG1=true → q.testBit x=wantedBit 48 x)
    (budget : viable 48 q weightsG1=true) :
    ∃ rows,check 48 q weightsG1 rows=true := by
  have h := complete_chart scheme1 48 weightsG1 282647520678174 _ interp1 nodes1 fixed1 cover1 quad restr budget
  exact (List.not_mem_nil h).elim
end Binary57.Cost
