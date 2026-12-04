import Binary57.HyperFiveRows
import Binary57.FiveQuartet
import Binary57.QuartetBridge
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks HyperScores
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} {D:Chart C 6 2} {z:Word 6}

theorem five_row_bound (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (branch:delta C=144)
    (m:D.nConst=5) (R:RowData D z) :
    (if D.qBase z=1 ∧ ((R.f 0).val:ℤ)%2=1 then 96 else 0)≤∑ u,third (D.word z u) := by
  have h:=D.heights_plane hk ev (by omega) z; have a:=D.a_le z
  rw [m] at h a
  have n:(∑ u,((R.f u).val:ℤ))≤3+2*(D.qBase z).val:=by simp_rw [←R.height_at]; omega
  rw [sum_four] at n
  have bound:=all_five (D.qBase z) (R.f 0) (R.f r01) (R.f r10) (R.f r11)
    (R.common r01) (R.common r10) (R.common r11) n ⟨R.cap _,R.cap _,R.cap _,R.cap _⟩
  have he (u:Word 2):height (D.word z u).val=((R.f u).val:ℤ):=R.height_at u
  simpa only [sum_four,third,D.q_descends hk ev (by omega : delta C≠128),R.time_at,he] using bound.1

variable (D)
theorem root_cubic_lower (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (branch:delta C=144) (top:∀ x:C,wt x.val≤44) : -4788≤∑ u,third (D.word 0 u) := by
  have p (u:Word 2) (nz:u≠0) : 0≤third (D.word 0 u) := by
    have q:halfBit (D.word 0 u).val=0:=(D.q_descends hk ev (by omega) 0 u).trans (by simp [qBase,halfBit])
    have b:=four_height (ev (D.word 0 u)); rw [q,ZMod.val_zero] at b
    have w:=top (D.word 0 u)
    have l:=height_nonneg_word hd ev (D.word 0 u) (fun e=>nz (congrArg Prod.snd (D.coords.map_eq_zero_iff.mp e)))
    have upper:height (D.word 0 u).val≤4:=by change hammingNorm _≤44 at w; omega
    rw [third,HyperScores.time_at ev,q]
    generalize height (D.word 0 u).val=t at l upper ⊢; interval_cases t <;> decide
  have a:=p r01 (by decide); have b:=p r10 (by decide); have c:=p r11 (by decide)
  have zero:D.word 0 0=0:=D.coords.map_zero
  rw [sum_four,zero,show third (0:C)= -4788 by norm_num [third,c3,S,scale,tval_zero,height,halfBit]]; omega

theorem hyper_five_few (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=5) (top:∀ x:C,wt x.val≤44) : (nonsing C).card≤2 := by
  by_contra! many
  let I:=(nonsing C).image D.frequency
  let off:=Finset.univ.erase (0:Word 6)
  have mark {p} (mp:p∈nonsing C) : marked C p:=(Finset.mem_filter.mp (Finset.mem_filter.mp mp).1).2
  have size:I.card=(nonsing C).card:=Finset.card_image_of_injOn (fun i mi j mj=>D.frequency_inj hi i j (mark mi) (mark mj))
  have sub:I⊆off:=by
    intro z mz; obtain ⟨i,mi,rfl⟩:=Finset.mem_image.mp mz
    exact Finset.mem_erase.mpr ⟨D.frequency_ne hf i (mark mi),Finset.mem_univ _⟩
  have award:(∑ z∈off,if z∈I then (96:ℤ) else 0)=96*(nonsing C).card:=by
    rw [←Finset.sum_filter,show off.filter (·∈I)=I from by ext z; simp only [Finset.mem_filter]; exact ⟨And.right,fun h=>⟨sub h,h⟩⟩]
    simp [size,mul_comm]
  have wrap (f:C→ℤ) : (∑ z∈off,∑ u,f (D.word z u))+(∑ u,f (D.word 0 u))=∑ x:C,f x := by
    rw [show off=Finset.univ.erase (0:Word 6) from rfl,Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    have h:=D.coords.toEquiv.sum_comp f; rw [Fintype.sum_prod_type] at h; exact h
  have r3:=D.root_cubic_lower hk hd ev branch top
  have c3:=(HyperScores.general_totals D hk ev hf hi branch hr).1; rw [m] at c3
  have h3:=wrap third; rw [c3] at h3
  have lower (z:Word 6) (nz:z∈off) : (if z∈I then 96 else 0)≤∑ u,third (D.word z u) := by
    obtain ⟨R⟩:=D.five_row_data hk hd ev hf hi branch hr m top many z (Finset.mem_erase.mp nz).1
    have h:=five_row_bound hk ev branch m R
    by_cases hit:z∈I
    · have plus:=marked_odd_fibre hk hd ev hf hi top (by omega) hr R hit
      rw [if_pos plus] at h; rw [if_pos hit]; exact h
    · rw [if_neg hit]; split_ifs at h <;> omega
  have bound:=Finset.sum_le_sum (s:=off) lower; rw [award] at bound
  have lines:=eleven_lines hk hd hf hi ev; omega
end Binary57.Chart
