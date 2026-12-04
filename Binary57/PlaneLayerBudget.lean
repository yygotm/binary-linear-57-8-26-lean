import Binary57.PlaneMarks
import Binary57.HeightLayers
namespace Binary57.Chart.PlaneMap
open Binary58 BinaryBasics CodeArithmetic Marks Symplectic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
variable {C:BinaryCode 57} {D:Chart C 6 2} {ell:Bool} (A:PlaneMap D ell)
noncomputable def vs (z:Word 6) := if planeModel ell z=0 then ∑ u:Word 2,D.ht (A.e z) u else 0

theorem vs_total (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) :
    ∑ z:Word 6,A.vs z=singularTotal C-7 := by
  let f (x:C) := if halfBit x.val=0 then height x.val else 0
  have cut:=Finset.sum_erase_add (Finset.univ:Finset C) f (Finset.mem_univ 0)
  change singularTotal C+f 0=∑ x:C,f x at cut
  have all:=D.coords.toEquiv.sum_comp f
  rw [Fintype.sum_prod_type] at all
  change (∑ z:Word 6,∑ u:Word 2,f (D.word z u))=∑ x:C,f x at all
  have eq:=Equiv.sum_comp A.e.toEquiv (fun z:Word 6=>∑ u:Word 2,f (D.word z u))
  change (∑ z:Word 6,∑ u:Word 2,f (A.word z u))=_ at eq
  have row (z:Word 6) : (∑ u:Word 2,f (A.word z u))=A.vs z := by
    unfold f; simp_rw [A.word_value hk ev ub]; by_cases zq:planeModel ell z=0 <;> simp [vs,zq,word,ht]
  simp_rw [row] at eq
  rw [all,←cut,show f 0= -7 by norm_num [f,halfBit,height]] at eq; omega

theorem vs_off (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) :
    2*(∑ z∈Finset.univ.erase (0:Word 6),A.vs z)=2*singularTotal C-15+D.nConst := by
  have sum:=A.vs_total hk ev ub
  have h:=D.heights_plane hk ev ub 0
  have q0:D.qBase 0=0:=by simp [qBase,halfBit]
  have a0:D.aConst 0=0:=by simp [aConst]
  rw [q0,a0,ZMod.val_zero] at h
  have mod0:planeModel ell 0=0:=by cases ell <;> simp [planeModel]
  have cut:=Finset.sum_erase_add (Finset.univ:Finset (Word 6)) A.vs (Finset.mem_univ 0)
  have vz : A.vs 0=∑ u:Word 2,D.ht 0 u := by simp [vs,mod0]
  rw [vz,sum] at cut; omega

theorem vs_nonneg (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (z:Word 6) (nz:z≠0) : 0≤A.vs z := by
  unfold vs; split
  · apply Finset.sum_nonneg; intro u _
    exact height_nonneg_word hd ev _ (fun h=>nz (A.e.map_eq_zero_iff.mp (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp h))))
  · rfl

theorem vs_lower (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) (m:D.nConst=9)
    (z:Word 6) (q:planeModel ell z=0) (a:5≤D.aConst (A.e z)) : 1≤A.vs z := by
  have h:=D.heights_plane hk ev ub (A.e z)
  rw [A.value,q,ZMod.val_zero,m] at h
  rw [vs,if_pos q]; omega
end Binary57.Chart.PlaneMap
