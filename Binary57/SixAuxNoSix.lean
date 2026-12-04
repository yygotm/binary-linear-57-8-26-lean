import Binary57.ExcessDualCheck
import Binary57.SixAuxKernel
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem six_aux_missing_six (hr:Module.finrank F (radical C)=2)
    (T:ExcessEvaluation D 6) (dim:Module.finrank F T.eval.range=4)
    (ev:∀ x,2∣wt (T.eval x)) (x:Word 6) : wt (T.eval x)≠6 := by
  obtain ⟨u,orth,lo,hi⟩:=T.codim_two_check hr (by omega) ev
  have sum:wt u+wt (u+1)=6:=by
    unfold wt
    rw [norm_eq_sum,norm_eq_sum,←Finset.sum_add_distrib]
    have e (i:Fin 6):(u i).val+((u+1) i).val=1:=
      (by decide : ∀ b:F,b.val+(b+1).val=1) _
    simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_fin]
    rfl
  have w:wt u=3:=by omega
  intro weight
  have eq:T.eval x=1:=by
    funext i
    have z:∀ v:Word 6,wt v=6→v=1:=by decide +kernel
    exact congrFun (z (T.eval x) weight) i
  have r:=orth x
  rw [eq] at r
  have theWeight:(wt u:F)=dot u (1:Word 6):=by
    simp only [wt,norm_eq_sum,Nat.cast_sum,ZMod.natCast_zmod_val,dot,mul_one,Pi.one_apply]
  rw [w,r] at theWeight
  exact (by decide : (3:F)≠0) theWeight

theorem six_aux_rank_four_nonsingular (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (T:ExcessEvaluation D 6) (Q:Word 6→F) (h:ℕ)
    (eps1:eps h=1) (s:D.qBase D.markSum=1) (even:∀ x,2∣wt (T.eval x))
    (dim:Module.finrank F T.eval.range=4)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x) :
    False := by
  have ns:D.markSum≠0:=by
    intro z
    rw [z,show D.qBase 0=0 by simp [qBase,halfBit]] at s
    exact zero_ne_one s
  have height:=law D.markSum ns
  rw [s,ZMod.val_one,signedMarks,D.mark_singular hk ev br hi hr empty D.markSum s,atom,
    if_pos rfl,eps1,zero_add,one_mul] at height
  have cap:wt (T.eval D.markSum)≤6:=by
    unfold wt hammingNorm
    exact (Finset.card_filter_le _ _).trans (by decide)
  exact D.six_aux_missing_six hr T dim even D.markSum (by omega)

end Binary57.Chart
