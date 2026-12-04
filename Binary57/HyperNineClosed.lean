import Binary57.QuartetBridge
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks HyperScores
open Binary60 (lines lines_nonneg)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem hyper_no_nine (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) (top:∀ x:C,wt x.val≤44) : D.nConst≠9 := by
  intro m
  let I:=(nonsing C).image D.frequency
  let off:=Finset.univ.erase (0:Word 6)
  have mark {p} (mp:p∈nonsing C) : marked C p:=(Finset.mem_filter.mp (Finset.mem_filter.mp mp).1).2
  have size:I.card=(nonsing C).card:=Finset.card_image_of_injOn (fun i mi j mj=>D.frequency_inj hi i j (mark mi) (mark mj))
  have small:(nonsing C).card≤9:=by
    have le:=Finset.card_le_card (Finset.filter_subset (fun i=>halfBit (rep C i).val=1) (selected C))
    change (nonsing C).card≤(selected C).card at le
    rw [marked_group D hr] at le; change (nonsing C).card≤D.nConst at le; omega
  have sub:I⊆off:=by
    intro z mz; obtain ⟨i,mi,rfl⟩:=Finset.mem_image.mp mz
    exact Finset.mem_erase.mpr ⟨D.frequency_ne hf i (mark mi),Finset.mem_univ _⟩
  have award:(∑ z∈off,if z∈I then (48:ℤ) else 0)=48*(nonsing C).card:=by
    rw [←Finset.sum_filter,show off.filter (·∈I)=I from by ext z; simp only [Finset.mem_filter]; exact ⟨And.right,fun h=>⟨sub h,h⟩⟩]
    simp [size,mul_comm]
  have wrap (f:C→ℤ) : (∑ z∈off,∑ u,f (D.word z u))+(∑ u,f (D.word 0 u))=∑ x:C,f x := by
    rw [show off=Finset.univ.erase (0:Word 6) from rfl,Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    have h:=D.coords.toEquiv.sum_comp f; rw [Fintype.sum_prod_type] at h; exact h
  obtain ⟨r3,r2⟩:=D.root_at_nine hk hd ev hf hi branch hr m top
  obtain ⟨c3,c2⟩:=HyperScores.totals D hk ev hf hi branch hr m
  have h3:=wrap third; have h2:=wrap second; rw [r3,c3] at h3; rw [r2,c2] at h2
  have lower (z:Word 6) (nz:z∈off) : (if z∈I then 48 else 0)≤∑ u,third (D.word z u) := by
    obtain ⟨R⟩:=D.row_data hk hd ev hf hi branch hr m top z (Finset.mem_erase.mp nz).1
    have h:=(R.row_bounds hk ev (by omega)).1
    by_cases hit:z∈I
    · have plus:=marked_odd_fibre hk hd ev hf hi top (by omega) hr R hit
      rw [if_pos plus] at h; rw [if_pos hit]; exact h
    · rw [if_neg hit]; split_ifs at h <;> omega
  have bound:=Finset.sum_le_sum (s:=off) lower; rw [award] at bound
  have cap:lines C Finset.univ≤15:=by omega
  have peak (x:C) : tval x.val≤7 := by
    have w:=D.weight_cap_144 hk hd ev hf hi branch hr (by omega) top x
    have t:=weight_t (ev x); change hammingNorm _≤42 at w
    by_contra! big; have eight:tval x.val=8:=by omega
    have ne:x≠0:=by rintro rfl; simp [tval_zero] at eight
    obtain ⟨j,hj⟩:=active_bit ne
    obtain ⟨eq,pos⟩:=local_inequality hk hd hf hi ev x j hj
    dsimp only at eq pos; rw [eq,eight] at pos
    have nn:=lines_nonneg C (Binary58.outside x.val); norm_num1 at pos; omega
  have upper (z:Word 6) (nz:z∈off) : (∑ u,second (D.word z u))≤0 := by
    obtain ⟨R⟩:=D.row_data hk hd ev hf hi branch hr m top z (Finset.mem_erase.mp nz).1
    exact (R.row_bounds hk ev (by omega)).2 (fun u=>peak _)
  have up:=Finset.sum_nonpos upper; omega

theorem hyper_five_or_seven (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) (top:∀ x:C,wt x.val≤44) : D.nConst=5 ∨ D.nConst=7 := by
  have list:=D.small_eliminated hk hd ev hf hi (Or.inr branch) hr top
  have cap:=D.hyper_at_most_nine hk hd ev hf hi branch hr top
  have nine:=D.hyper_no_nine hk hd ev hf hi branch hr top
  simp only [List.mem_cons,List.not_mem_nil,or_false] at list; omega
end Binary57.Chart
