import Binary57.SixAuxEvaluation
import Binary57.NineAuxiliaryEmbedding
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem mark_mass_is_bit (hi:Function.Injective (column C))
    (hr:Module.finrank F (radical C)=2) (x:Word 6) :
    D.planeMarkMass x=0 ∨ D.planeMarkMass x=1 := by
  rw [D.mark_mass_indicator hi hr x]
  split_ifs <;> simp

theorem aux28_kernel_sign {n h:ℕ} (T:ExcessEvaluation D n) (Q:Word 6→F)
    (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x)
    (x:T.eval.ker) (xs:x.val≠0) :
    D.qBase x.val=0 ∨ (x.val=D.markSum ∧ eps h= -1) := by
  rcases Binary60.Low.bitCases (D.qBase x.val) with r|r
  · exact Or.inl r
  · right
    have v:=law x.val xs
    rw [LinearMap.mem_ker.mp x.property,show wt (0:Word n)=0 by simp [wt],r,ZMod.val_one,
      signedMarks,D.mark_singular hk ev br hi hr empty x.val r,zero_add,atom] at v
    by_cases eq:x.val=D.markSum
    · rw [if_pos eq,mul_one] at v
      refine ⟨eq,?_⟩
      unfold eps at v ⊢
      split_ifs at v ⊢ <;> omega
    · rw [if_neg eq,mul_zero] at v
      omega

theorem aux28_kernel_contains_sum {n h:ℕ} (T:ExcessEvaluation D n) (Q:Word 6→F)
    (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (nx:D.markSum≠0) (s:D.qBase D.markSum=1) (par:eps h= -1)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x) :
    D.markSum∈T.eval.ker := by
  have r:=law D.markSum nx
  rw [s,ZMod.val_one,signedMarks,D.mark_singular hk ev br hi hr empty _ s,zero_add,atom,if_pos rfl,mul_one,par] at r
  have up:(Q D.markSum).val≤1:=Nat.le_of_lt_succ (Q D.markSum).val_lt
  have w:wt (T.eval D.markSum)=0:=by omega
  exact LinearMap.mem_ker.mpr (hammingNorm_eq_zero.mp w)

theorem aux28_signed_by_weight {n h:ℕ} (T:ExcessEvaluation D n) (Q:Word 6→F)
    (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x)
    (x:Word 6) (xn:x≠0) (ns:x≠D.markSum) :
    (wt (T.eval x)=2 → D.signedMarks h x=0) ∧
    (wt (T.eval x)=4 → D.signedMarks h x=if D.qBase x=0 then 1 else 0) ∧
    (wt (T.eval x)=6 → D.signedMarks h x=1) := by
  have v:=law x xn
  have z: D.signedMarks h x=0 ∨ D.signedMarks h x=1:=by
    rw [signedMarks,atom,if_neg ns,mul_zero,add_zero]
    exact D.mark_mass_is_bit hi hr x
  have q : (Q x).val≤1:=Nat.le_of_lt_succ (Q x).val_lt
  have t : (D.qBase x).val≤1:=Nat.le_of_lt_succ (D.qBase x).val_lt
  refine ⟨fun e=>?_,fun e=>?_,fun e=>?_⟩
  · omega
  · rw [e] at v
    rcases Binary60.Low.bitCases (D.qBase x) with h|h <;> rw [h] at v ⊢
    · rw [ZMod.val_zero] at v
      rw [if_pos rfl]; omega
    · rw [ZMod.val_one] at v
      rw [if_neg one_ne_zero]; omega
  · omega

end Binary57.Chart
