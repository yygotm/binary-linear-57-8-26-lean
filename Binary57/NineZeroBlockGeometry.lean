import Binary57.NineZeroChart
import Binary57.FiveEvenGramModel
namespace Binary57.NineZero.NineChart
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9} (H:NineChart D m)

theorem pair_nondeg (hr:Module.finrank F (radical C)=2) (x:blockCode H.kind)
    (zero:∀ y,H.pair x y=0) : x=0 := by
  apply H.E.symm.injective
  rw [map_zero]
  apply D.quotientPair_inj hr
  rw [map_zero]
  apply LinearMap.ext
  intro y
  have h:=zero (H.E y)
  unfold pair at h
  rw [H.E.symm_apply_apply] at h
  exact h

theorem point_injective (hi:Function.Injective (column C))
    (hr:Module.finrank F (radical C)=2) : Function.Injective H.point := by
  intro i j eq
  exact H.perm.symm.injective (D.markedAt_inj m hi hr (H.E.injective eq))

theorem point_nonzero (hf:full C) (hr:Module.finrank F (radical C)=2) (i:Fin 9):
    H.point i≠0:=fun h=>D.markedAt_ne m hf hr _ (H.E.map_eq_zero_iff.mp h)

noncomputable def blockPoint (H:NineChart D m) (k:Fin 4):blockCode H.kind :=
  ∑ j:Fin 9,if shapeLabels H.kind j=k then H.point j else 0

theorem blockPoint_dual (hr:Module.finrank F (radical C)=2) (k:Fin 4) (y:blockCode H.kind):
    H.pair (H.blockPoint k) y=blockCount H.kind k y.val := by
  unfold pair blockPoint
  simp only [map_sum,LinearMap.sum_apply]
  rw [blockCount_eq]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e:shapeLabels H.kind i=k
  · rw [if_pos e,if_pos e]
    exact H.point_eval hr i y
  · rw [if_neg e,if_neg e,map_zero,map_zero,LinearMap.zero_apply]

theorem blockPoint_eq (hr:Module.finrank F (radical C)=2) (i j:Fin 4):
    H.blockPoint i=H.blockPoint j := by
  have h: H.blockPoint i+H.blockPoint j=0 := by
    apply H.pair_nondeg hr
    intro y
    unfold pair
    rw [map_add,map_add,LinearMap.add_apply]
    change H.pair (H.blockPoint i) y+H.pair (H.blockPoint j) y=0
    rw [H.blockPoint_dual hr,H.blockPoint_dual hr]
    have eq:blockCount H.kind i y.val=blockCount H.kind j y.val:=y.property i j
    rw [eq,CharTwo.add_self_eq_zero]
  apply Subtype.ext
  have hv:(H.blockPoint i).val+(H.blockPoint j).val=0:=congrArg Subtype.val h
  exact (add_eq_zero_iff_eq _ _).mp hv

private theorem block_count_unit (k j:Fin 4) (i:Fin 9):
    blockCount k j (unit 9 i)=if shapeLabels k i=j then 1 else 0 := by
  rw [blockCount_eq]
  simp only [unit,Pi.single_apply]
  by_cases b:shapeLabels k i=j
  · rw [if_pos b]
    have fun' (p:Fin 9):
        (if shapeLabels k p=j then (if p=i then (1:F) else 0) else 0)=
          if p=i then 1 else 0:=by by_cases e:p=i <;> simp [e,b]
    simp only [fun',Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  · rw [if_neg b]
    apply Finset.sum_eq_zero
    intro p _
    by_cases e:p=i <;> simp [e,b]

def twoWord (k:Fin 4) (i j:Fin 9) (h:shapeLabels k i=shapeLabels k j) : blockCode k :=
  ⟨unit 9 i+unit 9 j,by
    intro a b
    rw [map_add,map_add,block_count_unit,block_count_unit,block_count_unit,block_count_unit,h]
    simp [CharTwo.add_self_eq_zero]⟩

theorem twoWord_point (hr:Module.finrank F (radical C)=2) (i j a:Fin 9)
    (h:shapeLabels H.kind i=shapeLabels H.kind j):
    H.pair (H.point a) (twoWord H.kind i j h)=unit 9 i a+unit 9 j a:=H.point_eval hr a _

theorem twoWord_small (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (i j:Fin 9) (ne:i≠j)
    (h:shapeLabels H.kind i=shapeLabels H.kind j) :
    H.form (twoWord H.kind i j h)=1 := by
  have nz:twoWord H.kind i j h≠0:=by
    intro r
    have e:=congrArg (fun u:blockCode H.kind=>u.val i) r
    change unit 9 i i+unit 9 j i=0 at e
    simp [unit,Pi.single_apply,ne] at e
  refine H.form_small hk hd ev br _ nz ?_
  change wt (unit 9 i+unit 9 j)≤2
  have incl:(Finset.univ.filter (fun t:Fin 9=>(unit 9 i+unit 9 j) t≠0))⊆{i,j}:=by
    intro t ht
    by_contra nt
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at nt
    have r: (unit 9 i+unit 9 j) t=0:=by simp [unit,Pi.single_apply,nt.1,nt.2]
    exact (Finset.mem_filter.mp ht).2 r
  exact (Finset.card_le_card incl).trans (by rw [Finset.card_pair ne])

end Binary57.NineZero.NineChart
