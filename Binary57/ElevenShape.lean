import Binary57.TwoTight

namespace Binary57.BalancedChart
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
variable {C : BinaryCode 57} (D : BalancedChart C)

def spike (k : ℤ) (v u : Word 2) : ℤ := if u=v then k else 0

private theorem at_peak (f : Word 2 → ℤ) (nn : ∀ u,0 ≤ f u) {k : ℤ} {v : Word 2}
    (total : ∑ u,f u=k) (peak : f v=k) : f=spike k v := by
  have eq := Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ v)
  have zero : ∑ u ∈ Finset.univ.erase v,f u=0 := by omega
  have all := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => nn u)).mp zero
  funext u
  by_cases h : u=v
  · simpa [h,spike] using peak
  · simpa [spike,h] using all u (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)

theorem eleven_shape (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (top : ∀ x : C,wt x.val≤48) (bal : delta C=128)
    (m : D.m=11) (no : D.A 10=0) {z : Word 6} (nz : z∈Nz)
    (tight : D.energy z=cap (D.a z)-128*(D.T z 0%2)) :
    (D.a z=4 ∧ D.T z=fun _ => 0) ∨
    (D.a z=6 ∧ ∃ v,D.T z=spike 2 v) ∨
    (D.a z=8 ∧ D.T z=fun _ => 1) ∨
    (D.a z=8 ∧ ∃ v,D.T z=spike 4 v) := by
  have bound := D.a_bounds hk hd ev top bal nz
  have ne : D.a z≠10 := by
    intro he
    have h : 0<(Nz.filter (fun x => D.a x=10)).card := Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨nz,he⟩⟩
    change (0:ℕ)<(Nz.filter (fun x => D.a x=10)).card at h
    unfold A at no; omega
  have val : D.a z=4 ∨ D.a z=6 ∨ D.a z=8 := by omega
  have bounds (u : Word 2) := D.nonzero_heights hd ev top (Finset.mem_erase.mp nz).1 u
  have par := D.constant_parity hk hd ev top bal z
  have total := D.sum_heights ev z
  have row := D.heights_sum4 ev z
  have nn := fun u => (bounds u).1
  have b0 := bounds 0; have b1 := bounds r01; have b2 := bounds r10; have b3 := bounds r11
  have p1 := par r01; have p2 := par r10; have p3 := par r11
  rcases val with h|h|h
  · left; refine ⟨h,?_⟩
    have zero : ∑ u,D.T z u=0 := by omega
    exact funext (fun u => (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => nn x)).mp zero u (Finset.mem_univ _))
  · right; left; refine ⟨h,?_⟩
    have even : D.T z 0%2=0 := by
      by_contra hpar
      have ho : D.T z 0%2=1 := by omega
      have lo (u : Word 2) : 1≤D.T z u := by have := par u; have := nn u; omega
      have h0 := lo 0; have h1 := lo r01; have h2 := lo r10; have h3 := lo r11
      omega
    have pk : D.T z 0=2 ∨ D.T z r01=2 ∨ D.T z r10=2 ∨ D.T z r11=2 := by omega
    have ex : ∃ v,D.T z v=2 := by
      rcases pk with q|q|q|q <;> exact ⟨_,q⟩
    obtain ⟨v,p⟩ := ex
    exact ⟨v,at_peak _ nn (by omega) p⟩
  · right; right
    by_cases odd : D.T z 0%2=1
    · left; refine ⟨h,?_⟩
      have low (u : Word 2) : 0≤D.T z u-1 := by have := par u; have := nn u; omega
      have zero : ∑ u,(D.T z u-1)=0 := by
        rw [Finset.sum_sub_distrib]; simp only [Finset.sum_const,Finset.card_univ,show Fintype.card (Word 2)=4 by decide,nsmul_eq_mul,mul_one]; omega
      funext u
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => low x)).mp zero u (Finset.mem_univ _)
      omega
    · right; refine ⟨h,?_⟩
      have bit : D.T z 0%2=0 := by omega
      have all (j : ℤ) (hj : j ∈ [D.T z 0,D.T z r01,D.T z r10,D.T z r11]) : 0≤j ∧ j≤4 ∧ j%2=0 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl|rfl|rfl <;> omega
      have ht := D.energy_two ev z
      change D.energy z=_ at ht
      rw [h,bit] at tight
      norm_num [cap] at tight
      have pk := single_large all (by omega) (by omega)
      have ex : ∃ v,D.T z v=4 := by
        rcases pk with q|q|q|q <;> exact ⟨_,q⟩
      obtain ⟨v,p⟩ := ex
      exact ⟨v,at_peak _ nn (by omega) p⟩

end Binary57.BalancedChart
