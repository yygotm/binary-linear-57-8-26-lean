import Binary57.BlockMatch
import Binary57.Residual46
import Binary57.AlignedSection
namespace Binary57.Cost
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical

theorem chart_of_heavy {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (unbalanced : delta C≠128) (c : C) (w : wt c.val=48 ∨ wt c.val=46) :
    ∃ i : Fin 9,Nonempty (Aligned c i) := by
  let E := (outsideL c).range
  obtain ⟨dim,qr,dist,odd⟩ := outside_parameters hk hd ev hf hi unbalanced c w
  obtain ⟨fullE,proj⟩ := outside_projective c hf hi
  have length := outside_card c.val
  change (outside c.val).card+wt c.val=57 at length
  have card : Fintype.card (outside c.val)=(outside c.val).card := Fintype.card_coe _
  rcases w with n|n
  · rw [n] at qr dist length
    obtain ⟨i,wi,φ,table⟩ := block_match E dim qr (by omega) dist odd fullE proj
    exact ⟨i,align_section ev c (n.trans wi.symm) φ table⟩
  · rw [n] at qr dist length
    obtain ⟨i,wi,φ,table⟩ := residual_46_model E dim qr (by omega) dist
    exact ⟨i,align_section ev c (n.trans wi.symm) φ table⟩
end Binary57.Cost
