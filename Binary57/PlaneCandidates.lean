import Binary57.SmallElliptic
import Binary57.HeightLayers
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical
set_option maxRecDepth 6144
variable {C : BinaryCode 57} (D : Chart C 6 2)

 

theorem small_eliminated (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (hf : full C) (hi : Function.Injective (column C)) (deltaCase:delta C=112 ∨ delta C=144)
    (dim : Module.finrank F (radical C)=2) (top : ∀ x:C,wt x.val≤44) :
    D.nConst∈[5,7,9,11,13,15] := by
  have ub : delta C≠128 := by omega
  have sz := D.root_size hk hd ev ub
  have three := D.three_impossible hk hd ev ub
  have one : D.nConst≠1 := by
    intro h; rcases deltaCase with a|a
    · obtain ⟨S⟩ := D.single_of_size hf h; exact S.impossible hk hd ev a dim top
    · exact D.one_impossible_144 hk hd ev hf hi a dim h
  simp only [List.mem_cons,List.not_mem_nil,or_false]; omega

theorem marks_large (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (hf : full C) (hi : Function.Injective (column C)) (deltaCase:delta C=112 ∨ delta C=144)
    (dim : Module.finrank F (radical C)=2) (top : ∀ x:C,wt x.val≤44) :
    (nonsing C).Nonempty → D.nConst=5 ∨ D.nConst=9 := by
  rintro ⟨p,mem⟩
  have marked := (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2
  have q := (Finset.mem_filter.mp mem).2
  obtain ⟨⟨z,v⟩,h⟩ := D.coords.surjective (rep C p)
  change D.word z v=rep C p at h
  have nr : delta C≠128 := by omega
  have nz : D.qBase z=1 := by rw [←D.q_descends hk ev nr z v,h]; exact q
  have R (x:C) : dot x.val (D.word z 0).val=x.val p := by
    have f := rep_at marked x; rw [←h] at f
    have e := D.root_add z 0 v; rw [zero_add] at e
    rw [e,Submodule.coe_add,dot_add_right,show dot x.val (D.word 0 v).val=0 from D.root v x,add_zero] at f; exact f
  have good := D.nonsingular_fibre_good hk hd ev hf hi top nr p z R nz
  have zero := (R (D.word z 0)).symm.trans (Symplectic.alternating ev _)
  have m := D.positive_mark_size hk hd ev nr p z good zero
  have opts := D.small_eliminated hk hd ev hf hi deltaCase dim top
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts; omega
end Binary57.Chart
