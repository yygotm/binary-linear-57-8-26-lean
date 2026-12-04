import Binary57.PlaneCharacter
import Binary57.PlaneFrequency
import Binary57.HyperNineZero
import Binary57.ThreeShortenings
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem nine_three (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=9) (top:∀ x:C,wt x.val≤44) : 3≤(nonsing C).card := by
  obtain ⟨e,law⟩:=D.model_coordinates hk ev hr false branch
  let A:PlaneMap D false:=⟨e,law⟩
  obtain ⟨p,mp⟩:=A.nine_needs_mark hk hd ev hf hi branch hr m
  obtain ⟨G,hp⟩:=D.goodPoint_at hk hd ev hf hi top (by omega) p mp
  have gp:G.p∈nonsing C:=hp ▸ mp
  let P:=D.group 0
  have group:selected C=P:=marked_group D hr
  have inP:G.p∈P:=group ▸ (Finset.mem_filter.mp gp).1
  have mark {i} (h:i∈P) : marked C i:= (Finset.mem_filter.mp (group.symm ▸ h : i∈selected C)).2
  have freq:=D.frequency_good hr G (mark inP)
  have symmetric (x y:Word 6) : D.quotientPair x y=D.quotientPair y x:=dot_comm _ _
  have single (i) (mi:i∈P) : 8+2*(D.phase i G.z).val+(if i=G.p then 12 else 0)≤
      ∑ y∈D.outside G.z,(D.phase i y).val := by
    have h:=D.outside_column hk ev hr branch G.z (D.frequency i) G.one (D.frequency_ne hf i (mark mi))
    have iff:D.frequency i=G.z ↔ i=G.p:=⟨fun eq=>D.frequency_inj hi i G.p (mark mi) (mark inP) (eq.trans freq.symm),fun h=>h ▸ freq⟩
    rw [if_congr iff rfl rfl,symmetric G.z (D.frequency i)] at h
    simpa only [D.phase_frequency i (mark mi)] using h
  have total:=Finset.sum_le_sum (s:=P) single
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_comm] at total
  have bonus:(∑ i∈P,if i=G.p then (12:ℕ) else 0)=12:=by simp [inP]
  simp only [bonus,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at total
  have a:6≤D.aConst G.z:=by rcases (G.a_cases (Or.inr m)).2 m with h|h <;> omega
  have s:P.card=9:=m
  change P.card*8+2*D.aConst G.z+12≤∑ y∈D.outside G.z,D.aConst y at total
  rw [s] at total
  have row (y:Word 6) (my:y∈D.outside G.z) : D.singularFibre y=(D.aConst y:ℤ)-4 := by
    have q: D.qBase y=0:=(Finset.mem_filter.mp my).2.1
    have h:=D.heights_plane hk ev (by omega) y
    rw [q,m,ZMod.val_zero] at h; rw [singularFibre,if_pos q]; omega
  have sum:=Finset.sum_congr (s₁:=D.outside G.z) rfl row
  rw [Finset.sum_sub_distrib,Finset.sum_const,D.outside_size hk ev hr branch _ G.one,←Nat.cast_sum] at sum
  have sub:D.outside G.z⊆Finset.univ.erase 0 := by
    intro y my; apply Finset.mem_erase.mpr; refine ⟨?_,Finset.mem_univ _⟩
    intro zero; have t: D.quotientPair G.z y=1:=(Finset.mem_filter.mp my).2.2
    rw [zero,map_zero] at t; exact zero_ne_one t
  have up:=Finset.sum_le_sum_of_subset_of_nonneg (f:=D.singularFibre) sub (fun i hi _=>D.fibre_nonneg hd ev _ (Finset.mem_erase.mp hi).1)
  have all:=D.fibre_off hk ev (by omega); have sing:=(singular_plane hk ev hf hi D hr).2 branch
  rw [m] at all sing; rw [nsmul_eq_mul] at sum; norm_num1 at sum; rw [sum] at up; omega

theorem nine_descends (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=9) (top:∀ x:C,wt x.val≤44) (y:Word 6) (u:Word 2) :
    heightParity (D.word y u).val=heightParity (D.word y 0).val :=
  D.descend_at_three hk hd ev hf hi top (by omega) (D.nine_three hk hd ev hf hi branch hr m top) y u
end Binary57.Chart
