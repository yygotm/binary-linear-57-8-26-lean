import Binary57.NineOneInside
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1550000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

def chartWord (p:F) (y:Word 4) (b:F) (r:Word 2):C :=
  D.word (M.e (bits2 b p,y)) r

def wordChart : (F × Word 4 × F × Word 2) ≃ C where
  toFun v:=M.chartWord v.1 v.2.1 v.2.2.1 v.2.2.2
  invFun x:=let ⟨z,r⟩:=D.coords.symm x
    let ⟨p,y⟩:=M.e.symm z
    (p 1,y,p 0,r)
  left_inv v:=by
    obtain ⟨p,y,b,r⟩:=v
    change ((M.e.symm (D.coords.symm (D.coords (M.e (bits2 b p,y),r))).1).1 1,
      (M.e.symm (D.coords.symm (D.coords (M.e (bits2 b p,y),r))).1).2,
      (M.e.symm (D.coords.symm (D.coords (M.e (bits2 b p,y),r))).1).1 0,
      (D.coords.symm (D.coords (M.e (bits2 b p,y),r))).2)=_
    rw [D.coords.symm_apply_apply,M.e.symm_apply_apply]
    rfl
  right_inv x:=by
    obtain ⟨⟨z,r⟩,rfl⟩:=D.coords.surjective x
    obtain ⟨⟨p,y⟩,rfl⟩:=M.e.surjective z
    change M.chartWord ((M.e.symm (D.coords.symm (D.coords (M.e (p,y),r))).1).1 1)
      (M.e.symm (D.coords.symm (D.coords (M.e (p,y),r))).1).2
      ((M.e.symm (D.coords.symm (D.coords (M.e (p,y),r))).1).1 0)
      (D.coords.symm (D.coords (M.e (p,y),r))).2 = _
    rw [D.coords.symm_apply_apply,M.e.symm_apply_apply]
    have e:bits2 (p 0) (p 1)=p:=by funext i; fin_cases i <;> rfl
    unfold chartWord
    rw [e]
    rfl

theorem chartWord_zero : M.chartWord 0 0 0 0=0:=by
  unfold chartWord
  rw [show (bits2 0 0, (0:Word 4))=0 by decide,map_zero]
  exact D.coords.map_zero

theorem chartWord_ne (p:F) (y:Word 4) (b:F) (r:Word 2)
    (ne:p≠0 ∨ y≠0 ∨ b≠0 ∨ r≠0):M.chartWord p y b r≠0 := by
  intro e
  have h:M.wordChart (p,y,b,r)=M.wordChart (0,0,0,0):=e.trans M.chartWord_zero.symm
  have z:=M.wordChart.injective h
  simp only [Prod.mk.injEq] at z
  rcases z with ⟨rfl,rfl,rfl,rfl⟩
  simp at ne

theorem chart_sum {S:Type*} [AddCommMonoid S] (f:C→S):
    (∑ x:C,f x)=∑ p:F,∑ y:Word 4,∑ b:F,∑ r:Word 2,f (M.chartWord p y b r) := by
  have h:=Equiv.sum_comp M.wordChart f
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_prod_type] at h
  exact h.symm

theorem chart_q (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (p:F) (y:Word 4) (b:F) (r:Word 2):
    halfBit (M.chartWord p y b r).val=anis (bits2 b p)+hyp4 y := by
  unfold chartWord
  rw [D.q_descends hk ev (by omega),M.form]

end Binary57.Chart.OneProjection
