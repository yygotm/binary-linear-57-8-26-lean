import Binary57.ElevenRows
import Binary57.BalancedFour

namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
namespace BalancedChart
variable {C : BinaryCode 57} (D : BalancedChart C)

theorem not_eleven (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (top : ∀ x : C,wt x.val≤48) (bal : delta C=128) (dim : Module.finrank F (radical C)=2) :
    D.m≠11 := by
  intro m
  obtain ⟨no,seven,tight⟩ := D.eleven_tight hk hd ev hf hi top bal dim m
  have shape (z : Word 6) (hz : z∈Nz) := D.eleven_shape hk hd ev top bal m no hz (tight z hz)
  obtain ⟨n4,n6,n8⟩ := D.eleven_counts hk hd ev hf hi top bal m
  rw [no] at n4 n6 n8
  norm_num1 at n4 n6 n8
  obtain ⟨r1,r2,r3,_,_,eta⟩ := D.eleven_baseline hk hd ev top bal dim m
  have pow := D.square_off_zero hi etaChar
  change (∑ z ∈ Nz,_) = _ at pow
  rw [eta] at pow; norm_num1 at pow
  have co (z : Word 6) (hz : z∈Nz) : D.a z ∈ ({4,6,8} : Finset ℕ) := by
    rcases shape z hz with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> simp [h]
  have sc := D.by_a co floorScore
  norm_num [floorScore,n4,n6,n8] at sc
  change (∑ z ∈ Nz,floorScore (D.a z))=_ at sc
  have bit : (∑ z ∈ Nz,D.T z 0%2)=(D.oddFibres.card:ℤ) := by
    unfold oddFibres; rw [Finset.card_filter]; push_cast
    apply Finset.sum_congr rfl; intro z _; split_ifs <;> omega
  have lower := Finset.sum_le_sum (s:=Nz) (fun z hz => score_of_shape (D.Q z 0) (shape z hz))
  simp_rw [D.score_eq ev] at lower
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    sc,bit,seven,pow,D.sum_cubes hk hf hi ev r1 r2 r3] at lower
  have B : Binary60.lines C Finset.univ ≤16 := by omega
  have four : ∃ z ∈ Nz,∃ v,D.T z=spike 4 v := by
    by_contra! nofour
    have sub : Nz.filter (fun z => D.a z=8) ⊆ D.oddFibres := by
      intro z hz
      obtain ⟨nz,az⟩ := Finset.mem_filter.mp hz
      rcases shape z nz with ⟨h,_⟩|⟨h,_⟩|⟨_,all⟩|⟨_,v,f⟩
      · omega
      · omega
      · exact Finset.mem_filter.mpr ⟨nz,by rw [all]; decide⟩
      · exact (nofour z nz v f).elim
    have le := Finset.card_le_card sub
    unfold A at n8; omega
  obtain ⟨z,_,v,pattern⟩ := four
  have peak : D.T z v=4 := by rw [pattern]; simp [spike]
  let c := D.word z v
  have h := four_height (ev c)
  change 4*D.T z v=(wt c.val:ℤ)-28+2*(halfBit c.val).val at h
  have b := (halfBit c.val).val_lt
  change (halfBit c.val).val<2 at b
  have w : wt c.val=42 ∨ wt c.val=44 := by omega
  have nz : c≠0 := by intro hc; simp [hc,wt] at w
  obtain ⟨j,hj⟩ := active_bit nz
  obtain ⟨e,l⟩ := local_inequality hk hd hf hi ev c j hj
  rw [e] at l
  dsimp only at l
  have := Binary60.lines_nonneg C (outside c.val)
  have wt' := weight_t (ev c)
  change (wt c.val:ℤ)=_ at wt'
  rcases w with w|w
  · have t : tval c.val=8 := by omega
    rw [t] at l; norm_num1 at l; omega
  · have t : tval c.val=9 := by omega
    rw [t] at l; norm_num1 at l; omega

end BalancedChart

theorem balanced_impossible {C : BinaryCode 57} (hk : rank C=8)
    (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C,2 ∣ wt x.val)
    (hf : full C) (hi : Function.Injective (column C)) : delta C ≠ 128 := by
  intro bal
  have top := weight_le_fortyeight hk hd hf hi ev
  have cand := candidates hk hd ev
  rw [bal] at cand
  have dims : Module.finrank F (radical C)=2 ∨ Module.finrank F (radical C)=4 := by
    unfold Candidate at cand; omega
  rcases dims with dim|dim
  · obtain ⟨D⟩ := balanced_chart hk ev dim bal
    rcases D.m_seven_or_eleven hk hd ev top bal dim with m|m
    · exact D.not_seven hk hd ev hf hi top bal dim m
    · exact D.not_eleven hk hd ev hf hi top bal dim m
  · exact balanced_not_radical_four hk hd ev top bal dim

end Binary57
