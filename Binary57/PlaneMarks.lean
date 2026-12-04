import Binary57.PlaneNormal
import Binary57.MarkedCounts
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Symplectic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} {D:Chart C 6 2}
structure PlaneMap (D:Chart C 6 2) (ell:Bool) where
  e : Word 6 ≃ₗ[F] Word 6
  value : ∀ x,D.qBase (e x)=planeModel ell x

namespace PlaneMap
variable {ell:Bool} (A:PlaneMap D ell)
noncomputable def point (i:Fin 57) : Word 6 := A.e.symm (D.coords.symm (rep C i)).1
def word (y:Word 6) (u:Word 2) : C := D.word (A.e y) u
theorem polar (ev:∀ x:C,2∣wt x.val) (x y:Word 6) : D.quotientPair (A.e y) (A.e x)=stdPair 3 0 x y := by
  have h:=A.value (x+y)
  unfold qBase at h; rw [map_add,map_add,halfBit_add ev] at h
  change D.qBase (A.e x)+D.qBase (A.e y)+D.quotientPair (A.e y) (A.e x)=_ at h
  rw [A.value,A.value,model_add] at h; exact add_left_cancel h

theorem evaluate (ev:∀ x:C,2∣wt x.val) (i:Fin 57) (m:marked C i) (y:Word 6) (u:Word 2) :
    (A.word y u).val i=stdPair 3 0 y (A.point i) := by
  let z:=D.coords.symm (rep C i)
  have e : rep C i=D.word (A.e (A.point i)) z.2 := by
    unfold point; rw [A.e.apply_symm_apply]; exact (D.coords.apply_symm_apply _).symm
  rw [←rep_at m,e]; exact (quotient_dot D _ _ u z.2).trans (A.polar ev _ _)

theorem word_surj (x:C) : ∃ y u,A.word y u=x := by
  obtain ⟨⟨v,u⟩,rfl⟩:=D.coords.surjective x
  exact ⟨A.e.symm v,u,by unfold word; rw [A.e.apply_symm_apply]; rfl⟩

theorem point_nonzero (ev:∀ x:C,2∣wt x.val) (hf:full C) (i:Fin 57) (m:marked C i) :
    A.point i≠0 := by
  intro zero; apply hf i; ext x; change x.val i=0
  obtain ⟨y,u,rfl⟩:=A.word_surj x
  rw [A.evaluate ev i m,zero,std6_eval]; simp

theorem point_inj (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C)) (i j:Fin 57)
    (mi:marked C i) (mj:marked C j) (eq:A.point i=A.point j) : i=j := by
  apply hi; ext x; change x.val i=x.val j
  obtain ⟨y,u,rfl⟩:=A.word_surj x; rw [A.evaluate ev i mi,A.evaluate ev j mj,eq]

theorem rep_value (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) (i:Fin 57) :
    halfBit (rep C i).val=planeModel ell (A.point i) := by
  let z:=D.coords.symm (rep C i)
  have h:D.word z.1 z.2=rep C i:=D.coords.apply_symm_apply _
  rw [←h,D.q_descends hk ev ub]; unfold point; rw [←A.value,A.e.apply_symm_apply]

theorem word_value (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) (y:Word 6) (u:Word 2) :
    halfBit (A.word y u).val=planeModel ell y := (D.q_descends hk ev ub _ _).trans (A.value y)

end PlaneMap
end Binary57.Chart
