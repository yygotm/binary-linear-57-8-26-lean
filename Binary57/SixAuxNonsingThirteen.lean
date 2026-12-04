import Binary57.SixAuxRankFive
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic Symplectic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem six_nonsing_thirteen_plane (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (ns:D.markSum≠0) (s:D.qBase D.markSum=1)
    (T:ExcessEvaluation D 6) (Q:Word 6→F)
    (par:∀ x,2∣wt (T.eval x)) (dim:Module.finrank F T.eval.range=5)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 6 x):
    ∃ y:Word 6,T.eval y=1 ∧ D.qBase y=0 ∧ D.quotientPair D.markSum y=1 ∧
      (∀ x,x∈T.eval.ker↔x=0∨x=D.markSum) ∧
      ∃ E:(Word 2×Word 4)≃ₗ[F] Word 6,
        E (unit 2 0,0)=D.markSum ∧ E (unit 2 1,0)=y ∧
        ∀ k w,D.qBase (E (k,w))=k 0+k 0*k 1+ell4 w :=by
  have sr:=D.aux28_kernel_contains_sum T Q hk ev br hi hr empty ns s (by decide) law
  obtain ⟨z,zn,zlaw⟩:=D.six_eval_kernel T dim
  have ez:D.markSum=z:=((zlaw _).mp sr).resolve_left ns
  have ker (x:Word 6):x∈T.eval.ker↔x=0∨x=D.markSum:=by rw [ez]; exact zlaw x
  have a:(1:Word 6)∈T.eval.range:=by
    rw [D.six_eval_range T dim par,mem_evenSix]
    decide
  obtain ⟨y,eval⟩:=a
  have qzero (x:Word 6) (v:T.eval x=1):D.qBase x=0:=by
    have xn:x≠0:=by
      intro e
      rw [e,map_zero] at v
      exact (by decide : (0:Word 6)≠1) v
    have xs:x≠D.markSum:=by
      intro e
      rw [e,LinearMap.mem_ker.mp sr] at v
      exact (by decide : (0:Word 6)≠1) v
    have w:wt (T.eval x)=6:=by rw [v]; decide
    have b: D.signedMarks 6 x=1:=(D.aux28_signed_by_weight T Q hk ev br hi hr empty law x xn xs).2.2 w
    apply (Binary60.Low.bitCases _).resolve_right
    intro no
    rw [signedMarks,D.mark_singular hk ev br hi hr empty _ no,atom,if_neg xs,mul_zero,add_zero] at b
    exact zero_ne_one b
  have qy:=qzero y eval
  have qz:=qzero (y+D.markSum) (by rw [map_add,eval,LinearMap.mem_ker.mp sr,add_zero])
  have p:D.quotientPair D.markSum y=1:=by
    have e:=D.base_add ev y D.markSum
    rw [qz,qy,s,zero_add] at e
    exact (by decide : ∀ p:F,0=1+p→p=1) _ e
  have p':D.quotientPair (y+D.markSum) y=1:=by
    rw [map_add,LinearMap.add_apply,show D.quotientPair y y=0 from alternating ev (D.word y 0),p,zero_add]
  obtain ⟨R,R0,R1,q⟩:=D.hyperbolic_split4 hk ev br hr (y+D.markSum) y qz qy p'
  let J:Word 2≃ₗ[F] Word 2 := {
    toFun := fun x=>![x 0,x 0+x 1]
    invFun := fun x=>![x 0,x 0+x 1]
    left_inv := by decide
    right_inv := by decide
    map_add' := by intro a b; funext i; fin_cases i <;> simp [Pi.add_apply] <;> abel
    map_smul' := by intro a b; funext i; fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring }
  let E:=(J.prodCongr (LinearEquiv.refl F (Word 4))).trans R
  refine ⟨y,eval,qy,p,ker,E,?_,?_,fun k w=>?_⟩
  · change R (J (unit 2 0),0)=_
    have e:J (unit 2 0)=unit 2 0+unit 2 1:=by
      change (![unit 2 0 0,unit 2 0 0+unit 2 0 1]:Word 2)=_
      decide
    rw [e,show (unit 2 0+unit 2 1,(0:Word 4))=(unit 2 0,0)+(unit 2 1,0) by simp,
      map_add,R0,R1]
    funext i
    exact (by decide : ∀ a b:F,(a+b)+a=b) _ _
  · change R (J (unit 2 1),0)=_
    have h:J (unit 2 1)=unit 2 1:=by
      change (![unit 2 1 0,unit 2 1 0+unit 2 1 1]:Word 2)=_
      decide
    rw [h,R1]
  · change D.qBase (R (J k,w))=_
    rw [q]
    have e:hyper (J k)=k 0+k 0*k 1:=by
      change k 0*(k 0+k 1)=_
      exact (by decide : ∀ a b:F,a*(a+b)=a+a*b) _ _
    rw [e]

end Binary57.Chart
