import Binary57.NineZeroTriplePoint
import Binary57.NineSingularModelOrbit
namespace Binary57.NineZero.NineChart
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2300000

def axes : Fin 3→Plane :=![unit 2 0,unit 2 1,unit 2 0+unit 2 1]
def cycle : Fin 3→Plane :=![axes 1,axes 2,axes 0]
def anchor (one:Bool):Plane :=if one then axes 0 else 0
def pick (one:Bool) (t:Fin 3):F:=if one=true ∧ t=0 then 1 else 0

theorem possible_first : ∀ t:Fin 3,∀ k:Plane,symplectic k (axes t)=1→
    k=cycle t ∨ k=cycle t+axes t :=by decide +kernel
theorem possible_second : ∀ t:Fin 3,∀ k:Plane,symplectic k (axes t)=0→
    k=0 ∨ k=axes t :=by decide +kernel

 

theorem triangle_bits : ∀ a b c:F,∀ one:Bool,
    a • axes 0+b • axes 1+c • axes 2=anchor one→
    a=pick one 0+c ∧ b=pick one 1+c ∧ c=pick one 2+c :=by decide +kernel

theorem sum_axes:∑ t:Fin 3,axes t=0:=by decide +kernel
theorem sum_cycle:∑ t:Fin 3,cycle t=0:=by decide +kernel
theorem axes_ne:∀ t:Fin 3,axes t≠0:=by decide
theorem axes_inj:Function.Injective axes:=by decide
theorem all_axes:∀ a:Plane,a≠0→∃ t:Fin 3,axes t=a:=by decide

namespace TwoTriplesCoordinates

variable {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9} {H:NineChart D m}
  {small:H.kind=0 ∨ H.kind=1} {G:H.TripleAligned small} (J:TwoTriplesCoordinates G)

theorem triangle_chart (ev:∀ x:C,2∣wt x.val)
    (hr:Module.finrank F (radical C)=2) (side:Bool) :
    ∃ p:Equiv.Perm (Fin 3),∀ t,jpoint (J.position (axis side (p t)))=axes t :=by
  have hit (t:Fin 3):∃ i,jpoint (J.position (axis side i))=axes t:=
    J.jpoint_surjective ev hr side _ (axes_ne t)
  choose p hp using hit
  have inj:Function.Injective p:=by
    intro a b e
    apply axes_inj
    rw [←hp a,←hp b,e]
  exact ⟨Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩,hp⟩

theorem left_k (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (i:Fin 3) (t:Fin 3)
    (axis:jpoint (J.position (left3 i))=axes t) :
    ∃ b:F,J.position (left3 i)=((cycle t+b • axes t,WittCoordinates.row (axes t)),axes t) :=by
  let x:=J.position (left3 i)
  have a:x.2=axes t:=by
    have b:=J.left_position ev hr i
    change x.1.2=WittCoordinates.row x.2 at b
    change WittCoordinates.row x.1.2=axes t at axis
    rw [b,show ∀ x:Plane,WittCoordinates.row (WittCoordinates.row x)=x from (by decide)] at axis
    exact axis
  have l:x.1.2=WittCoordinates.row (axes t):=by rw [J.left_position ev hr i,a]
  have q:WittCoordinates.form x=0:=(J.pos_law _).symm.trans (H.point_singular hk ev br hr empty _)
  have z:symplectic x.1.1 (axes t)=1:=by
    unfold WittCoordinates.form at q
    rw [l,a,show ∀ t:Fin 3,anis (axes t)=1 from (by decide)] at q
    rw [show ∀ k z:Plane,symplectic k z=dot k (WittCoordinates.row z) from (by decide +kernel)]
    exact (by decide : ∀ a:F,a+1=0→a=1) _ q
  rcases possible_first t x.1.1 z with i0|i1
  · exact ⟨0,Prod.ext (Prod.ext (by simpa only [zero_smul,add_zero] using i0) l) a⟩
  · exact ⟨1,Prod.ext (Prod.ext (by simpa only [one_smul] using i1) l) a⟩

theorem right_k (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (i:Fin 3) (t:Fin 3)
    (axis:jpoint (J.position (right3 i))=axes t) :
    ∃ b:F,J.position (right3 i)=((b • axes t,WittCoordinates.row (axes t)),0) :=by
  let x:=J.position (right3 i)
  have a:x.2=0:=J.right_position ev hr i
  have l:x.1.2=WittCoordinates.row (axes t):=by
    change WittCoordinates.row x.1.2=axes t at axis
    have z:=congrArg WittCoordinates.row axis
    rw [show ∀ x:Plane,WittCoordinates.row (WittCoordinates.row x)=x from (by decide)] at z
    exact z
  have q:WittCoordinates.form x=0:=(J.pos_law _).symm.trans (H.point_singular hk ev br hr empty _)
  have z:symplectic x.1.1 (axes t)=0:=by
    unfold WittCoordinates.form at q
    rw [l,a,show anis (0:Plane)=0 by decide,add_zero] at q
    rw [show ∀ k z:Plane,symplectic k z=dot k (WittCoordinates.row z) from (by decide +kernel)]
    exact q
  rcases possible_second t x.1.1 z with i0|i1
  · exact ⟨0,Prod.ext (Prod.ext (by simpa only [zero_smul] using i0) l) a⟩
  · exact ⟨1,Prod.ext (Prod.ext (by simpa only [one_smul] using i1) l) a⟩

include J in
theorem anchor_block (hr:Module.finrank F (radical C)=2) (k:Fin 4):
    H.E.symm (H.blockPoint k)=G.K (anchor (decide (H.kind=1))) :=by
  rw [H.blockPoint_eq hr k 0]
  rcases small with h|h
  · have nul:∀ i:Fin 9,shapeLabels H.kind i≠0:=by rw [h]; decide
    simp only [blockPoint,nul,ite_false,Finset.sum_const_zero,map_zero]
    change (0:Word 6)=G.K (anchor (decide (H.kind=1)))
    rw [show decide (H.kind=1)=false by simp [h]]
    change (0:Word 6)=G.K 0
    rw [map_zero]
  · have one:∀ i:Fin 9,shapeLabels H.kind i=0↔i=bottom3 0:=by rw [h]; decide
    simp only [blockPoint,one,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    change H.mark (bottom3 0)=_
    rw [G.sumAt,show decide (H.kind=1)=true by simp [h]]
    rfl

theorem triangle_sum (hr:Module.finrank F (radical C)=2) (side:Bool) (p:Equiv.Perm (Fin 3)):
    (∑ t:Fin 3,J.position (axis side (p t))).1.1=anchor (decide (H.kind=1)) :=by
  let a:Fin 3→Word 6:=fun i=>H.mark (axis side i)
  have mass:(∑ t:Fin 3,a t)=G.K (anchor (decide (H.kind=1))) :=by
    have eq (p:Fin 4) (j:Fin 3→Fin 9) (finset:∀ i:Fin 9,shapeLabels H.kind i=p↔i=j 0∨i=j 1∨i=j 2)
        (disj:Function.Injective j):
        H.blockPoint p=H.point (j 0)+H.point (j 1)+H.point (j 2):=by
      have v (i:Fin 9):(if shapeLabels H.kind i=p then H.point i else 0)=
        (if i=j 0 then H.point i else 0)+(if i=j 1 then H.point i else 0)+(if i=j 2 then H.point i else 0) :=by
        have sep (r s:Fin 3) (hne:r≠s):j r≠j s:=fun e=>hne (disj e)
        refine (if_congr (finset i) rfl rfl).trans ?_
        by_cases h0:i=j 0
        · have h1:i≠j 1:=fun e=>sep 0 1 (by decide) (h0.symm.trans e)
          have h2:i≠j 2:=fun e=>sep 0 2 (by decide) (h0.symm.trans e)
          rw [if_pos (Or.inl h0),if_pos h0,if_neg h1,if_neg h2,add_zero,add_zero]
        · by_cases h1:i=j 1
          · have h2:i≠j 2:=fun e=>sep 1 2 (by decide) (h1.symm.trans e)
            rw [if_pos (Or.inr (Or.inl h1)),if_neg h0,if_pos h1,if_neg h2,zero_add,add_zero]
          · by_cases h2:i=j 2
            · rw [if_pos (Or.inr (Or.inr h2)),if_neg h0,if_neg h1,if_pos h2,zero_add,zero_add]
            · rw [if_neg (not_or.mpr ⟨h0,not_or.mpr ⟨h1,h2⟩⟩),if_neg h0,if_neg h1,if_neg h2,zero_add,zero_add]
      simp only [blockPoint,v,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have f (kind:Fin 4) (small:kind=0∨kind=1):
        (∀ i:Fin 9,shapeLabels kind i=2↔i=left3 0∨i=left3 1∨i=left3 2) ∧
        (∀ i:Fin 9,shapeLabels kind i=3↔i=right3 0∨i=right3 1∨i=right3 2):=
      (by decide : ∀ kind:Fin 4,kind=0∨kind=1→
        (∀ i:Fin 9,shapeLabels kind i=2↔i=left3 0∨i=left3 1∨i=left3 2) ∧
        (∀ i:Fin 9,shapeLabels kind i=3↔i=right3 0∨i=right3 1∨i=right3 2)) kind small
    cases side
    · rw [←J.anchor_block hr 2,eq 2 left3 (f _ small).1 (by decide),map_add,map_add,Fin.sum_univ_three]
      rfl
    · rw [←J.anchor_block hr 3,eq 3 right3 (f _ small).2 (by decide),map_add,map_add,Fin.sum_univ_three]
      rfl
  have pr:∑ t:Fin 3,J.position (axis side (p t))=J.E.symm (G.K (anchor (decide (H.kind=1)))):=by
    change (∑ t:Fin 3,J.E.symm (a (p t)))=_
    rw [←map_sum,Equiv.sum_comp p a,mass]
  rw [pr,←J.markPlane,J.E.symm_apply_apply]

end TwoTriplesCoordinates
end Binary57.NineZero.NineChart
