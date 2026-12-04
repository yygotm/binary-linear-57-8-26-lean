import Binary57.MarkedAt
import Binary57.NineZeroLabelSizes
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem eval_char_sum {n:ℕ} (m:D.nConst=n) (hr:Module.finrank F (radical C)=2) (u:Word n) (x:Word 6):
    dot (D.siteEval m x) u = D.quotientPair (∑ i:Fin n,u i • D.markedAt m i) x := by
  unfold dot
  simp only [D.markedAt_eval m hr,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)

theorem mark_sum_even {n:ℕ} (m:D.nConst=n) (hr:Module.finrank F (radical C)=2)
    (z:D.markSum=0) : ∀ x,2∣wt (D.siteEval m x) := by
  intro x
  have h:=D.eval_char_sum m hr (fun _=>1) x
  simp only [one_smul,D.markedAt_sum m,z,map_zero,LinearMap.zero_apply] at h
  change (∑ i,D.siteEval m x i*1)=0 at h
  simp only [mul_one] at h
  have a : (wt (D.siteEval m x):F)=0:=by
    rw [wt,norm_eq_sum,Nat.cast_sum]
    simpa only [ZMod.natCast_zmod_val] using h
  exact (ZMod.natCast_eq_zero_iff _ _).mp a

theorem site_check_min3 {n:ℕ} (m:D.nConst=n) (hr:Module.finrank F (radical C)=2)
    (hf:full C) (hi:Function.Injective (column C)) (u:Word n) (un:u≠0)
    (orth:∀ x,dot (D.siteEval m x) u=0) : 3≤wt u := by
  have all: D.quotientPair (∑ i:Fin n,u i • D.markedAt m i)=0:=by
    apply LinearMap.ext
    intro x
    rw [←D.eval_char_sum m hr u x,orth,LinearMap.zero_apply]
  have v := D.quotientPair_inj hr (all.trans (map_zero _).symm)
  let S:=Finset.univ.filter (fun i:Fin n=>u i≠0)
  have sums : (∑ i∈S,D.markedAt m i)=0 := by
    have a (i:Fin n) : u i • D.markedAt m i=if u i≠0 then D.markedAt m i else 0 := by
      rcases Binary60.Low.bitCases (u i) with h|h <;> simp [h]
    change (∑ i:Fin n,u i • D.markedAt m i)=0 at v
    simp only [a,←Finset.sum_filter] at v
    exact v
  change 3≤S.card
  by_contra! h
  have c:S.card=0 ∨ S.card=1 ∨ S.card=2:=by omega
  rcases c with c|c|c
  · apply un
    funext i
    by_contra b
    have s:i∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩
    rw [Finset.card_eq_zero.mp c] at s
    exact Finset.notMem_empty _ s
  · obtain ⟨i,e⟩:=Finset.card_eq_one.mp c
    rw [e,Finset.sum_singleton] at sums
    exact D.markedAt_ne m hf hr i sums
  · obtain ⟨i,j,ij,e⟩:=Finset.card_eq_two.mp c
    rw [e,Finset.sum_insert (by simpa only [Finset.mem_singleton] using ij),Finset.sum_singleton] at sums
    have a:D.markedAt m i=D.markedAt m j:=(add_eq_zero_iff_eq _ _).mp sums
    exact ij (D.markedAt_inj m hi hr a)

theorem nine_zero_low (m:D.nConst=9) (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) (x:Word 6) (nz:x≠0)
    (small:wt (D.siteEval m x)≤2) : D.qBase x=1 := by
  have h:=D.fibre_floor hk hd ev ub x nz
  rw [D.site_weight] at small
  rcases Binary60.Low.bitCases (D.qBase x) with q|q
  · rw [m,q,ZMod.val_zero] at h
    omega
  · exact q

end Binary57.Chart
