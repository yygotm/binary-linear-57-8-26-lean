import Binary57.JointHalfLoss
import Binary57.ThirtySixGeometry
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57} (D:Chart C 6 2)

private theorem split_table :
    ∀ a b c d:Fin 5,a.val+b.val+c.val+d.val=8 →
      (a.val=0 ∨ b.val=0 ∨ c.val=0 ∨ d.val=0) →
      (3≤b.val+d.val ∧ b.val+d.val≤5) ∨
      (3≤c.val+d.val ∧ c.val+d.val≤5) ∨
      (3≤b.val+c.val ∧ b.val+c.val≤5) := by decide +kernel

 

theorem split_eight_fibre (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) (top:∀ x:C,wt x.val≤44)
    (z:Word 6) (ne:z≠0) (total:D.layerMass z=8) (zero:∃ u,D.ht z u=0) :
    ∃ ξ:Word 2,ξ≠0 ∧ 3≤D.halfMass z ξ ∧ D.halfMass z ξ≤5 := by
  have nn (u:Word 2):0≤D.ht z u:=height_nonneg_word hd ev _
    (fun e=>ne (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp e)))
  have cap (u:Word 2):D.ht z u≤4:=by
    have f:=D.ht_point hk ev ub z u
    have w:=top (D.word z u)
    have q: (D.qBase z).val<2:=(D.qBase z).val_lt
    omega
  let t (u:Word 2):Fin 5:=⟨(D.ht z u).toNat,by have :=cap u; omega⟩
  have e (u:Word 2):((t u).val:ℤ)=D.ht z u := Int.toNat_of_nonneg (nn u)
  have et:(t 0).val+(t r01).val+(t r10).val+(t r11).val=8:=by
    rw [layerMass,sum_four] at total
    exact_mod_cast (show ((t 0).val:ℤ)+(t r01).val+(t r10).val+(t r11).val=8 by simp only [e,total])
  obtain ⟨u,hu⟩:=zero
  have ez:(t u).val=0:=by have :=e u; omega
  have cases:= (by decide : ∀ a:Word 2,a=0 ∨ a=r01 ∨ a=r10 ∨ a=r11) u
  have zz:(t 0).val=0 ∨ (t r01).val=0 ∨ (t r10).val=0 ∨ (t r11).val=0:=by
    rcases cases with rfl|rfl|rfl|rfl <;> tauto
  have row (a b:Word 2) (y:3≤(t a).val+(t b).val ∧ (t a).val+(t b).val≤5) :
      3≤D.ht z a+D.ht z b ∧ D.ht z a+D.ht z b≤5 := by
    have aa:=e a; have bb:=e b; omega
  rcases split_table _ _ _ _ et zz with a|a|a
  · refine ⟨r01,by decide,?_⟩
    unfold halfMass; rw [sum_four]
    simp only [show dot r01 0=0 by decide,show dot r01 r01=1 by decide,show dot r01 r10=0 by decide,
      show dot r01 r11=1 by decide,zero_ne_one,ite_false,ite_true,zero_add,add_zero]
    exact row _ _ a
  · refine ⟨r10,by decide,?_⟩
    unfold halfMass; rw [sum_four]
    simp only [show dot r10 0=0 by decide,show dot r10 r01=0 by decide,show dot r10 r10=1 by decide,
      show dot r10 r11=1 by decide,zero_ne_one,ite_false,ite_true,zero_add,add_zero]
    exact row _ _ a
  · refine ⟨r11,by decide,?_⟩
    unfold halfMass; rw [sum_four]
    simp only [show dot r11 0=0 by decide,show dot r11 r01=1 by decide,show dot r11 r10=1 by decide,
      show dot r11 r11=0 by decide,zero_ne_one,ite_false,ite_true,zero_add,add_zero]
    exact row _ _ a
end Binary57.Chart
