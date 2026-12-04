import Binary57.PlaneFrequency
import Binary57.PlaneCharacter
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
variable {C:BinaryCode 57} (D:Chart C 6 2)
noncomputable def singularSites:= (Finset.univ.erase (0:Word 6)).filter (fun z=>D.qBase z=0)
theorem singular_card (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (branch:delta C=144) : D.singularSites.card=35 := by
  have h:=D.sign_plane hk ev (by omega)
  rw [sign_sum_zeros,show Fintype.card (Word 6)=64 by decide,branch] at h
  let S:=Finset.univ.filter (fun z=>D.qBase z=0)
  have m:(0:Word 6)∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [qBase,halfBit]⟩
  have eq:D.singularSites=S.erase 0 := by ext z; simp [singularSites,S]
  have rem:=Finset.card_erase_add_one m
  change 4*(2*(S.card:ℤ)-64)=_ at h
  rw [eq]; omega

theorem singular_eval_sum (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (branch:delta C=144) (hr:Module.finrank F (radical C)=2) :
    (∑ y∈D.singularSites,(D.aConst y:ℤ))=16*D.nConst+4*(nonsing C).card := by
  have pt (y:Word 6) (hy:y∈D.singularSites) : 2*D.singularFibre y=2*(D.aConst y:ℤ)+(1-(D.nConst:ℤ)) := by
    have q:D.qBase y=0:=(Finset.mem_filter.mp hy).2; have h:=D.heights_plane hk ev (by omega) y
    rw [q,ZMod.val_zero] at h; rw [singularFibre,if_pos q]; omega
  have s:=Finset.sum_congr (s₁:=D.singularSites) rfl pt
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,D.singular_card hk ev branch,nsmul_eq_mul] at s
  have e: (∑ y∈D.singularSites,D.singularFibre y)=∑ y∈Finset.univ.erase (0:Word 6),D.singularFibre y := by
    unfold singularSites; rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro y _
    by_cases q:D.qBase y=0 <;> simp [singularFibre,q]
  rw [e,D.fibre_off hk ev (by omega), (singular_plane hk ev hf hi D hr).2 branch] at s
  norm_num1 at s; linarith

theorem singular_near_min (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (branch:delta C=144) (n:ℕ) (m:D.nConst=2*n+1) (y:Word 6) (hy:y∈D.singularSites) : n≤D.aConst y := by
  obtain ⟨ne,q⟩:=Finset.mem_filter.mp hy
  have h:=D.heights_plane hk ev (by omega) y; rw [q,ZMod.val_zero,m] at h
  have nn:=Finset.sum_nonneg (s:=Finset.univ) (fun (u:Word 2) _=>height_nonneg_word hd ev (D.word y u)
    (fun e=>(Finset.mem_erase.mp ne).1 (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp e))))
  change 0≤∑ u,D.ht y u at nn; omega

theorem frequent_min (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144) (hr:Module.finrank F (radical C)=2)
    (n:ℕ) (m:D.nConst=2*n+1) : 35*((n:ℤ)+1)-16*D.nConst-4*(nonsing C).card≤
      ((D.singularSites.filter (fun y=>D.aConst y=n)).card:ℤ) := by
  have pt (y) (my:y∈D.singularSites) : (n:ℤ)+1≤D.aConst y+(if D.aConst y=n then (1:ℤ) else 0) := by
    have le:=D.singular_near_min hk hd ev branch n m y my; split_ifs <;> omega
  have h:=Finset.sum_le_sum (s:=D.singularSites) pt
  rw [Finset.sum_const,D.singular_card hk ev branch,nsmul_eq_mul,Finset.sum_add_distrib,
    D.singular_eval_sum hk ev hf hi branch hr,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  omega
end Binary57.Chart
