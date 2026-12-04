import Binary57.SixAuxRankFive
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem six_aux_nonsing_selection (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (h:ℕ) (s:D.qBase D.markSum=1) (T:ExcessEvaluation D 6) (Q:Word 6→F)
    (par:∀ x,2∣wt (T.eval x))
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x)
    (x:Word 6):
    D.planeMarkMass x=if D.qBase x=0 ∧ 4≤wt (T.eval x) then 1 else 0 :=by
  rcases Binary60.Low.bitCases (D.qBase x) with q|q
  · by_cases z:x=0
    · rw [z,D.no_origin_mark hr hf,map_zero,show wt (0:Word 6)=0 by decide]
      simp
    · have ne:x≠D.markSum:=fun e=>zero_ne_one (q.symm.trans ((congrArg D.qBase e).trans s))
      have sign:D.signedMarks h x=D.planeMarkMass x:=by
        rw [signedMarks,atom,if_neg ne,mul_zero,add_zero]
      have b:=D.aux28_signed_by_weight T Q hk ev br hi hr empty law x z ne
      rw [sign] at b
      have cap:wt (T.eval x)≤6:=(Finset.card_filter_le _ _).trans (by decide)
      have ww:=par x
      rcases (show wt (T.eval x)=0 ∨ wt (T.eval x)=2 ∨ wt (T.eval x)=4 ∨ wt (T.eval x)=6 by omega) with
        w|w|w|w
      · have g:=law x z
        rw [sign,w,q,ZMod.val_zero,Nat.cast_zero,mul_zero,zero_add] at g
        have v:D.planeMarkMass x=0∨D.planeMarkMass x=1:=D.mark_mass_is_bit hi hr x
        rw [w,if_neg (by omega)]
        rcases v with v|v <;> omega
      · rw [b.1 w,w,if_neg (by omega)]
      · rw [b.2.1 w,w,q]
        decide
      · rw [b.2.2 w,w,q]
        decide
  · rw [D.mark_singular hk ev br hi hr empty x q,q]
    simp

end Binary57.Chart
