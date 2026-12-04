import Binary57.HyperCapacity
import Binary57.PlaneCandidates
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical
set_option maxRecDepth 8192
variable {C:BinaryCode 57} (D:Chart C 6 2)

 

theorem hyper_at_most_nine (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) (top:∀ x:C,wt x.val≤44) : D.nConst≤9 := by
  by_contra! bad
  have no : ¬(nonsing C).Nonempty := by intro pos; have z:=D.marks_large hk hd ev hf hi (Or.inr branch) hr top pos; omega
  have eq : PlaneMap.singSites C=selected C := by
    apply Finset.filter_true_of_mem; intro p m
    apply (Binary60.Low.bitCases _).resolve_right; intro n; exact no ⟨p,Finset.mem_filter.mpr ⟨m,n⟩⟩
  obtain ⟨e,law⟩:=D.model_coordinates hk ev hr false branch
  let A:PlaneMap D false:=⟨e,law⟩
  have cap:=A.total_singular_cap hk hd ev hf branch
  rw [eq,marked_group D hr] at cap; change D.nConst≤10 at cap
  have odd:=(D.root_size hk hd ev (by omega)).1; omega
end Binary57.Chart
