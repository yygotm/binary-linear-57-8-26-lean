import Binary57.QuartetTable
import Binary57.HyperRowData
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks HyperScores
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 520000
variable {C:BinaryCode 57} {D:Chart C 6 2} {z:Word 6}
namespace RowData
variable (R:RowData D z)
theorem row_bounds (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) :
    ((if D.qBase z=1 ∧ ((R.f 0).val:ℤ)%2=1 then 48 else 0)≤∑ u,third (D.word z u)) ∧
    ((∀ u,tval (D.word z u).val≤7) → (∑ u,second (D.word z u))≤0) := by
  have n:=R.total; rw [sum_four] at n
  have bound:=all_quartets (D.qBase z) (R.f 0) (R.f r01) (R.f r10) (R.f r11)
    (R.common r01) (R.common r10) (R.common r11) n ⟨R.cap _,R.cap _,R.cap _,R.cap _⟩
  have he (u:Word 2) : height (D.word z u).val=((R.f u).val:ℤ):=R.height_at u
  simp only [sum_four,third,second,D.q_descends hk ev ub,R.time_at,he]
  exact ⟨bound.1,fun cap=>bound.2 ⟨cap _,cap _,cap _,cap _⟩⟩
end RowData

theorem marked_odd_fibre (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (top:∀ x:C,wt x.val≤44) (ub:delta C≠128)
    (hr:Module.finrank F (radical C)=2) (R:RowData D z) (mem:z∈(nonsing C).image D.frequency) :
    D.qBase z=1 ∧ ((R.f 0).val:ℤ)%2=1 := by
  obtain ⟨i,mi,eq⟩:=Finset.mem_image.mp mem
  obtain ⟨G,g⟩:=D.goodPoint_at hk hd ev hf hi top ub i mi
  have m:marked C G.p:=(Finset.mem_filter.mp (Finset.mem_filter.mp (g ▸ mi : G.p∈nonsing C)).1).2
  have freq:=D.frequency_good hr G m
  have iz:z=G.z:=eq.symm.trans (g ▸ freq)
  refine ⟨iz ▸ G.one,?_⟩
  have h:=(G.good 0).2 0 rfl; rw [zero_add] at h
  have at0:heightParity (0:Word 57)=1:=by norm_num [heightParity,height,halfBit]; decide
  change heightParity (D.word G.z 0).val=heightParity (0:Word 57) at h
  rw [at0,←iz] at h
  change ((D.ht z 0:ℤ):F)=1 at h
  rw [R.height_at] at h
  exact (ZMod.intCast_eq_intCast_iff' _ 1 2).mp (by simpa only [Int.cast_one] using h)
end Binary57.Chart
