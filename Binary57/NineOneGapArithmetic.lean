import Binary57.NineOneAggregate
namespace Binary57.NineOneAggregate
set_option maxRecDepth 8192

theorem gap_admissible (d v a b alpha:ℕ) (d12:d=1 ∨ d=2) (sum:a+b=v)
    (ord:b≤a) (half:a%2=alpha) (other:b%2=alpha) (bound:a-b≤6-2*d) :
    (a-b)∈(if (v/2+alpha)%2=1 then [2] else if d=1 then [0,4] else [0]) := by
  have p:v%2=0:=by omega
  have q:(a-b)%4=2*((v/2+alpha)%2):=by omega
  rcases d12 with rfl|rfl <;> by_cases h:(v/2+alpha)%2=1 <;>
    simp only [h,eq_self,show (2:ℕ)≠1 by decide,ite_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] <;> omega

theorem gap_possible (d v alpha:ℕ) (d12:d=1 ∨ d=2) (a b:ℕ) (sum:a+b=v)
    (ord:b≤a) (half:a%2=alpha) (other:b%2=alpha) (bound:a-b≤6-2*d) :
    (if (v/2+alpha)%2=1 then [2] else if d=1 then [0,4] else [0]).any
      (fun z=>decide (z≤v))=true := by
  apply List.any_eq_true.mpr
  exact ⟨a-b,gap_admissible d v a b alpha d12 sum ord half other bound,by
    apply decide_eq_true
    omega⟩

end Binary57.NineOneAggregate
