import Binary57.NineZeroNormalized
import Binary57.PlaneNormal
namespace Binary57.NineZero
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1650000

def blockCount (m:Fin 4) (k:Fin 4) : Word 9→ₗ[F] F :=
  Binary60.dotLin (fun j=>if shapeLabels m j=k then 1 else 0)

theorem blockCount_eq (m k:Fin 4) (y:Word 9) :
    blockCount m k y=∑ j:Fin 9,if shapeLabels m j=k then y j else 0 := by
  change (∑ j:Fin 9,y j*(if shapeLabels m j=k then 1 else 0))=_
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

def blockCode (m:Fin 4):Submodule F (Word 9) where
  carrier:={x | ∀ i j:Fin 4,blockCount m i x=blockCount m j x}
  zero_mem':=by intro i j; simp
  add_mem':=by
    intro x y hx hy i j
    simp only [map_add,show blockCount m i x=blockCount m j x from hx i j,
      show blockCount m i y=blockCount m j y from hy i j]
  smul_mem':=by
    intro a x hx i j
    simp only [map_smul,hx i j]

structure NineChart {C:BinaryCode 57} (D:Chart C 6 2) (m:D.nConst=9) where
  kind:Fin 4
  E:Word 6≃ₗ[F] (blockCode kind)
  perm:Fin 9≃Fin 9
  eval:∀ x,(E x).val=Binary57.Cost.permute perm.symm (D.siteEval m x)

variable {C:BinaryCode 57} (D:Chart C 6 2) (m:D.nConst=9)

theorem nine_block_chart (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (zero:D.markSum=0) :
    Nonempty (NineChart D m) := by
  obtain ⟨i,e,h⟩:=normalized_nine_labels D m hk hd ev hf hi br hr zero
  let P:Word 6→ₗ[F] Word 9:=(Binary57.Cost.permute e.symm).toLinearMap.comp (D.siteEval m)
  have pin:Function.Injective P:=(Binary57.Cost.permute e.symm).injective.comp
    (D.site_injective m (by decide) hk hd ev (by omega : delta C≠128))
  have eq:P.range=blockCode i:=by
    ext y
    obtain ⟨x,rfl⟩:=(Binary57.Cost.permute e.symm).surjective y
    constructor
    · rintro ⟨t,k⟩
      have f:D.siteEval m t=x:=(Binary57.Cost.permute e.symm).injective k
      have v:∀ i':Fin 4,blockCount i i' (Binary57.Cost.permute e.symm x)=
          ∑ a:Fin 9,if shapeLabels i a=i' then x (e.symm a) else 0:=fun i'=>blockCount_eq _ _ _
      intro a b
      rw [v,v]
      exact (h x).mp ⟨t,f⟩ a b
    · intro y
      have v (j:Fin 4):blockCount i j (Binary57.Cost.permute e.symm x)=
          ∑ a:Fin 9,if shapeLabels i a=j then x (e.symm a) else 0:=blockCount_eq _ _ _
      have t (a b:Fin 4):blockCount i a (Binary57.Cost.permute e.symm x)=
          blockCount i b (Binary57.Cost.permute e.symm x):=y a b
      simp only [v] at t
      obtain ⟨k,h⟩:=(h x).mpr t
      exact ⟨k,congrArg (Binary57.Cost.permute e.symm) h⟩
  let E:Word 6≃ₗ[F] blockCode i := (LinearEquiv.ofInjective P pin).trans (LinearEquiv.ofEq P.range _ eq)
  exact ⟨⟨i,E,e,fun _=>rfl⟩⟩

namespace NineChart
variable {D m} (H:NineChart D m)

def form (y:blockCode H.kind):F:=D.qBase (H.E.symm y)
def pair (x y:blockCode H.kind):F:=D.quotientPair (H.E.symm x) (H.E.symm y)

noncomputable def point (i:Fin 9):blockCode H.kind:=H.E (D.markedAt m (H.perm.symm i))

theorem point_eval (hr:Module.finrank F (radical C)=2) (i:Fin 9) (y:blockCode H.kind):
    H.pair (H.point i) y=y.val i := by
  unfold pair point
  rw [H.E.symm_apply_apply,←D.markedAt_eval m hr]
  have v:=congrFun (H.eval (H.E.symm y)) i
  rw [H.E.apply_symm_apply] at v
  exact v.symm

theorem pair_form (ev:∀ x:C,2∣wt x.val) (x y:blockCode H.kind):
    H.form (x+y)=H.form x+H.form y+H.pair x y := by
  unfold form pair
  rw [map_add,D.base_add ev]
  exact congrArg (fun b:F=>D.qBase (H.E.symm x)+D.qBase (H.E.symm y)+b)
    (dot_comm (D.sectionL (H.E.symm x)).val (D.sectionL (H.E.symm y)).val)

theorem point_singular (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (i:Fin 9):H.form (H.point i)=0 := by
  unfold form point
  rw [H.E.symm_apply_apply]
  exact D.markedAt_q m hk ev (by omega) hr empty _

theorem form_small (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (u:blockCode H.kind) (nz:u≠0)
    (small:wt u.val≤2):H.form u=1 := by
  let x:=H.E.symm u
  have xn:x≠0:=fun h=>nz (H.E.symm.map_eq_zero_iff.mp h)
  have eq:wt u.val=wt (D.siteEval m x):=by
    have e:=H.eval x
    rw [show H.E x=u from H.E.apply_symm_apply u] at e
    unfold wt
    rw [e,norm_eq_sum,norm_eq_sum]
    exact Equiv.sum_comp H.perm.symm (fun j=>(D.siteEval m x j).val)
  exact D.nine_zero_low m hk hd ev (by omega) x xn (eq ▸ small)

end NineChart
end Binary57.NineZero
