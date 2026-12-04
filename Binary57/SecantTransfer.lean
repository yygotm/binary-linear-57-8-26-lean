import Binary57.SecantChange
import Binary57.PlaneFrequency
import Binary57.FrameTransfer
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 720000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem secant_zero (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hr:Module.finrank F (radical C)=2) (ell:delta C=112) (i j:Fin 57) (mi:marked C i) (mj:marked C j)
    (qa:D.qBase (D.frequency i)=0) (qd:D.qBase (D.frequency j)=0)
    (ad:D.quotientPair (D.frequency i) (D.frequency j)=1) :
    ∃ u:Word 2,D.ht (D.frequency i+D.frequency j) u=0 := by
  by_contra! none
  let a:=D.frequency i; let d:=D.frequency j
  have ne:j≠i:=by intro e; subst j; exact zero_ne_one ((Symplectic.alternating ev (D.sectionL (D.frequency i))).symm.trans ad)
  obtain ⟨l,site⟩:=Fin.exists_succAbove_eq ne
  let rest: C→ₗ[F] Word 55:=(omitSite l).comp ((omitSite i).comp C.subtype)
  let frame:=D.secantFrame a d
  have size:Fintype.card frame=5:=by rw [Fintype.card_coe]; exact D.frame_size hk ev hr ell a d qa qd ad
  let nums:Fin 5 ≃ frame:=(Fintype.equivFinOfCardEq size).symm
  let P: C→ₗ[F] Word 6:=(LinearMap.fst F (Word 6) (Word 2)).comp D.coords.symm.toLinearMap
  let gain: C→ₗ[F] Word 5:=LinearMap.pi (fun b=>(D.quotientPair (a+d+(nums b).val)).comp P)
  let enc:=joinL rest gain
  have lo (x:C) (nz:x≠0) : 28≤wt (enc x) := by
    obtain ⟨⟨z,u⟩,rfl⟩:=D.coords.surjective x
    let w:=D.word z u
    change 28≤wt (joinL rest gain w); rw [join_weight]
    have v:P w=z:=by change (D.coords.symm (D.coords (z,u))).1=z; rw [D.coords.symm_apply_apply]
    have id (b:Fin 5) : gain w b=D.quotientPair (a+d+(nums b).val) z:=by change D.quotientPair _ (P w)=_; rw [v]
    have eq:wt (gain w)=D.added a d z := by
      unfold wt added; rw [norm_eq_sum]; simp_rw [id]
      rw [nums.sum_comp (fun b:frame=>(D.quotientPair (a+d+b.val) z).val)]
      exact Finset.sum_coe_sort frame (fun x:Word 6=>(D.quotientPair (a+d+x) z).val)
    have atsite (p:Fin 57) (mp:marked C p) : w.val p=D.quotientPair (D.frequency p) z := by
      change (D.word z u).val p=_; rw [D.eval,D.phase_frequency p mp,show D.restriction p u=0 from mp _ (D.root u),add_zero]
    have r:=omit_weight i w.val; have s:=omit_weight l (omitSite i w.val)
    change (w.val (i.succAbove l)).val+wt (rest w)=_ at s
    rw [site,atsite j mj] at s; rw [atsite i mi] at r
    have base:=hd w.val w.property (fun e=>nz (Subtype.ext e))
    change 26≤wt w.val at base; rw [eq]
    have ts:=D.ht_point hk ev (by omega) z u
    change 4*D.ht z u=(wt w.val:ℤ)-28+2*(D.qBase z).val at ts
    have h:=height_nonneg_word hd ev w nz
    change 0≤D.ht z u at h
    by_cases e:z=a+d
    · have non:D.ht z u≠0:=e ▸ none u
      have b1:=(D.quotientPair a z).val_lt; have b2:=(D.quotientPair d z).val_lt
      have b3:=(D.qBase z).val_lt
      change (D.quotientPair a z).val+_=wt w.val at r
      change (D.quotientPair d z).val+_= _ at s
      omega
    · have p:=D.secant_increment hk ev hr ell a d qa qd ad z e
      change (D.quotientPair a z).val+_=wt w.val at r
      change (D.quotientPair d z).val+_= _ at s
      omega
  have inj:Function.Injective enc:=LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro x he; by_contra nz; have h:=lo x nz; rw [he] at h; simp [wt] at h))
  apply Binary60.noCode60_unconditional
  exact ⟨enc.range,(LinearMap.finrank_range_of_inj inj).trans hk,fun _ ⟨x,eq⟩ ne=>
    eq ▸ lo x (fun zero=>ne (eq ▸ (zero ▸ enc.map_zero)))⟩
end Binary57.Chart
