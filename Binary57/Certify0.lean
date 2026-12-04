import Binary57.MaskMeaning
import Binary57.Scheme0
namespace Binary57.Cost
set_option maxRecDepth 32768
theorem nodes0 : scheme0.forced.all (fun e => e.1<64 && mandated 48 e.1 weightsG0 && Nat.testBit 282664700810582 e.1 == wantedBit 48 e.1)=true := by decide +kernel
theorem certified0 {q : Nat} (quad : QuadraticMask q)
    (restr : ∀ x<64,mandated 48 x weightsG0=true → q.testBit x=wantedBit 48 x)
    (budget : viable 48 q weightsG0=true) :
    ∃ rows,check 48 q weightsG0 rows=true := by
  have h := complete_chart scheme0 48 weightsG0 282664700810582 _ interp0 nodes0 fixed0 cover0 quad restr budget
  exact (List.not_mem_nil h).elim
end Binary57.Cost
