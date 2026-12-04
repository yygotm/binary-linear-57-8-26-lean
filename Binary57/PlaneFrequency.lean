import Binary57.PlaneGoodPoint
import Binary57.PlaneMarks
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Symplectic
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C:BinaryCode 57} (D:Chart C 6 2)
noncomputable def frequency (i:Fin 57) := (D.coords.symm (rep C i)).1
theorem phase_frequency (i:Fin 57) (mi:marked C i) (y:Word 6) :
    D.phase i y=D.quotientPair (D.frequency i) y := by
  let v:=D.coords.symm (rep C i)
  have eq:D.word v.1 v.2=rep C i:=D.coords.apply_symm_apply _
  have h:=rep_at mi (D.word y 0)
  rw [←eq,quotient_dot,D.eval,map_zero,add_zero] at h; exact h.symm

theorem frequency_inj (hi:Function.Injective (column C)) (i j:Fin 57) (mi:marked C i) (mj:marked C j)
    (e:D.frequency i=D.frequency j) : i=j := by
  apply hi; ext x; change x.val i=x.val j
  obtain ⟨⟨y,u⟩,rfl⟩:=D.coords.surjective x
  change (D.word y u).val i=(D.word y u).val j
  rw [D.eval,D.eval,D.phase_frequency i mi,D.phase_frequency j mj,e]
  change _+(D.word 0 u).val i=_+(D.word 0 u).val j
  exact congrArg (_+·) ((mi (D.word 0 u) (D.root u)).trans (mj (D.word 0 u) (D.root u)).symm)

theorem frequency_ne (hf:full C) (i:Fin 57) (mi:marked C i) : D.frequency i≠0 := by
  intro eq; apply hf i; ext x; change x.val i=0
  obtain ⟨⟨y,u⟩,rfl⟩:=D.coords.surjective x
  change (D.word y u).val i=0
  rw [D.eval,D.phase_frequency i mi,eq,map_zero,LinearMap.zero_apply,zero_add]
  exact mi _ (D.root u)

theorem frequency_good (hr:Module.finrank F (radical C)=2) (G:GoodPoint D)
    (marked:Marks.marked C G.p) : D.frequency G.p=G.z := by
  apply D.quotientPair_inj hr; apply LinearMap.ext; intro y
  rw [←D.phase_frequency G.p marked]
  have h := G.rep (D.word y 0)
  rw [quotient_dot,D.eval,map_zero,add_zero] at h; exact h.symm

noncomputable def singularFibre (y:Word 6) : ℤ := if D.qBase y=0 then ∑ u:Word 2,D.ht y u else 0
theorem fibre_off (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) :
    2*(∑ y∈Finset.univ.erase (0:Word 6),D.singularFibre y)=2*singularTotal C-15+D.nConst := by
  let f (x:C) := if halfBit x.val=0 then height x.val else 0
  have cut:=Finset.sum_erase_add (Finset.univ:Finset C) f (Finset.mem_univ 0)
  change singularTotal C+f 0=∑ x:C,f x at cut
  have all:=D.coords.toEquiv.sum_comp f; rw [Fintype.sum_prod_type] at all
  change (∑ y:Word 6,∑ u:Word 2,f (D.word y u))=_ at all
  have row (y:Word 6) : (∑ u:Word 2,f (D.word y u))=D.singularFibre y := by
    unfold f; simp_rw [D.q_descends hk ev ub]; by_cases z:D.qBase y=0 <;> simp [singularFibre,z,ht]
  simp_rw [row] at all
  rw [←cut,show f 0= -7 by norm_num [f,halfBit,height]] at all
  have h:=D.heights_plane hk ev ub 0
  have q0:D.qBase 0=0:=by simp [qBase,halfBit]
  have a0:D.aConst 0=0:=by simp [aConst]
  rw [q0,a0,ZMod.val_zero] at h
  have c:=Finset.sum_erase_add (Finset.univ:Finset (Word 6)) D.singularFibre (Finset.mem_univ 0)
  rw [show D.singularFibre 0=∑ u:Word 2,D.ht 0 u by simp [singularFibre,q0],all] at c; omega

theorem fibre_nonneg (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (y:Word 6) (nz:y≠0) :
    0≤D.singularFibre y := by
  unfold singularFibre; split
  · exact Finset.sum_nonneg (fun u _=>height_nonneg_word hd ev _ (fun eq=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp eq))))
  · rfl
end Binary57.Chart
