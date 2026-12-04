import Binary57.MaskMeaning
import Binary57.Scheme3
namespace Binary57.Cost
set_option maxRecDepth 32768
theorem nodes3 : scheme3.forced.all (fun e => e.1<64 && mandated 48 e.1 weightsG3 && Nat.testBit 282647520678166 e.1 == wantedBit 48 e.1)=true := by decide +kernel
theorem certified3 {q : Nat} (quad : QuadraticMask q)
    (restr : ∀ x<64,mandated 48 x weightsG3=true → q.testBit x=wantedBit 48 x)
    (budget : viable 48 q weightsG3=true) :
    ∃ rows,check 48 q weightsG3 rows=true := by
  have h := complete_chart scheme3 48 weightsG3 282647520678166 _ interp3 nodes3 fixed3 cover3 quad restr budget
  exact (List.not_mem_nil h).elim
end Binary57.Cost
