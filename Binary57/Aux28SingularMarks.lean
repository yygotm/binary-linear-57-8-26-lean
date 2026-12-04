import Binary57.Aux28SingularLifts
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem signed_marks_bit (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (h:ℕ) (lo:4≤h) (up:h≤7) (m:D.nConst=2*h+1) (nz:D.markSum≠0)
    (s:D.qBase D.markSum=0) (x:Word 6) :
    D.signedMarks h x=0 ∨ D.signedMarks h x=1 := by
  by_cases z:x=D.markSum
  · rw [z,signedMarks,atom,if_pos rfl,mul_one,D.mark_sum_membership hk hd ev hf hi br hr empty h lo up m nz s]
    unfold eps
    split
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  · rw [signedMarks,atom,if_neg z,mul_zero,add_zero]
    exact D.mark_mass_is_bit hi hr x

theorem auxiliary28_selected {n:ℕ} (T:ExcessEvaluation D n) (Q:Word 6→F) (cap:n≤6)
    (hr:Module.finrank F (radical C)=2) (hf:full C) (h:ℕ) (nz:D.markSum≠0)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x)
    (isBit:∀ x,D.signedMarks h x=0 ∨ D.signedMarks h x=1) (x:Word 6) :
    D.signedMarks h x=if wt (T.eval x)=6 ∨ wt (T.eval x)=4 ∧ D.qBase x=0 then 1 else 0 := by
  by_cases z:x=0
  · rw [z,D.signed_zero hr hf nz h,map_zero,show wt (0:Word n)=0 by simp [wt]]
    simp
  have e:=law x z
  have wtCap:wt (T.eval x)≤6:=(Finset.card_filter_le _ _).trans (by simpa using cap)
  have ub:(Q x).val≤1:=Nat.le_of_lt_succ (ZMod.val_lt _)
  by_cases w6:wt (T.eval x)=6
  · rw [if_pos (Or.inl w6)]
    rcases isBit x with y|y
    · rw [w6,y] at e
      have q:(D.qBase x).val≤1:=Nat.le_of_lt_succ (ZMod.val_lt _)
      omega
    · exact y
  by_cases w4:wt (T.eval x)=4
  · by_cases q:D.qBase x=0
    · rw [if_pos (Or.inr ⟨w4,q⟩)]
      rw [w4,q,ZMod.val_zero,Nat.cast_zero] at e
      rcases isBit x with y|y <;> omega
    · rw [if_neg (not_or.mpr ⟨w6,fun a=>q a.2⟩)]
      have one:D.qBase x=1:=(Binary60.Low.bitCases _).resolve_left q
      rw [w4,one,ZMod.val_one,Nat.cast_one] at e
      rcases isBit x with y|y <;> omega
  rw [if_neg (not_or.mpr ⟨w6,fun a=>w4 a.1⟩)]
  rcases isBit x with y|y
  · exact y
  · rw [y] at e
    rcases Binary60.Low.bitCases (D.qBase x) with q|q
    · rw [q,ZMod.val_zero,Nat.cast_zero] at e
      omega
    · rw [q,ZMod.val_one,Nat.cast_one] at e
      omega

end Binary57.Chart
