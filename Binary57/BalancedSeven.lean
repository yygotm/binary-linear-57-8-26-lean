import Binary57.TwoSigns
import Binary57.ConstantSpectrum
namespace Binary57.BalancedChart
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (supp mem_supp)
open scoped BigOperators Classical
set_option maxRecDepth 4096
variable {C : BinaryCode 57} (D : BalancedChart C)

noncomputable def oddFibres := Nz.filter (fun z => D.T z 0%2=1)

theorem odd_bound (ev : ∀ x : C,2 ∣ wt x.val) (dim : Module.finrank F (radical C)=2) :
    7 ≤ D.oddFibres.card := by
  let S := supp (fun z => heightParity (D.word z 0).val)
  have h := D.height_on_six ev dim
  change 8≤S.card at h
  have eq : S.erase 0=D.oddFibres := by
    ext z
    simp only [S,Finset.mem_erase,mem_supp,oddFibres,Finset.mem_filter,Nz,Finset.mem_univ,and_true]
    change (z≠0 ∧ (D.T z 0:F)≠0) ↔ z≠0 ∧ D.T z 0%2=1
    have cast := ZMod.intCast_zmod_eq_zero_iff_dvd (D.T z 0) 2
    constructor
    · rintro ⟨hn,hb⟩
      have nd : ¬ (2:ℤ) ∣ D.T z 0 := fun hh => hb (cast.mpr hh)
      exact ⟨hn,by omega⟩
    · rintro ⟨hn,hb⟩
      exact ⟨hn,fun h => by have hh := cast.mp h; omega⟩
  have drop := Finset.card_le_card (s:=S) (t:=insert 0 (S.erase 0)) (by
    intro x hx; by_cases e : x=0 <;> simp [e,hx])
  have up := Finset.card_insert_le 0 (S.erase 0)
  rw [← eq]; omega

theorem heights_sum4 (ev : ∀ x : C,2 ∣ wt x.val) (z : Word 6) :
    2*(D.T z 0 +D.T z r01 +D.T z r10+D.T z r11)=2*(D.a z:ℤ)+3-D.m := by
  simpa only [sum_four] using D.sum_heights ev z

theorem odd_cost (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (top : ∀ x : C,wt x.val≤48) (balanced : delta C=128)
    {z : Word 6} (hz : z∈D.oddFibres) : (D.m:ℤ)+5 ≤ 2*(D.a z:ℤ) := by
  obtain ⟨zm,odd⟩ := Finset.mem_filter.mp hz
  have low (u : Word 2) : 1≤D.T z u := by
    have p := D.constant_parity hk hd ev top balanced z u
    have ge := (D.nonzero_heights hd ev top (Finset.mem_erase.mp zm).1 u).1
    omega
  have h := D.heights_sum4 ev z
  have a := low 0; have b := low r01; have c := low r10; have d := low r11
  omega

theorem not_seven (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (top : ∀ x : C,wt x.val≤48) (balanced : delta C=128) (dim : Module.finrank F (radical C)=2) :
    D.m≠7 := by
  intro m
  have counts := D.seven_counts hk hd ev hf hi top balanced m
  let A₆ := Nz.filter (fun z => D.a z=6)
  have incl : D.oddFibres ⊆ A₆ := by
    intro z hz
    obtain ⟨nz,_⟩ := Finset.mem_filter.mp hz
    obtain ⟨par,upper,_⟩ := D.a_bounds hk hd ev top balanced nz
    have low := D.odd_cost hk hd ev top balanced hz
    exact Finset.mem_filter.mpr ⟨nz,by omega⟩
  have eq : D.oddFibres=A₆ := Finset.eq_of_subset_of_card_le incl (by
    have h := counts.2.2; change (A₆.card:ℤ)=7 at h
    have lo := D.odd_bound ev dim; omega)
  have row (z : Word 6) (nz : z∈Nz) :
      (D.signedGroup nuChar z)^2 = if D.a z=4 then 16 else 0 := by
    have bound := D.a_bounds hk hd ev top balanced nz
    have neg := (Finset.mem_erase.mp nz).1
    have low (u : Word 2) := (D.nonzero_heights hd ev top neg u).1
    have a := low 0; have b := low r01; have c := low r10; have d := low r11
    have t := D.heights_sum4 ev z
    have signs := (D.three_signs ev z).1
    have p := D.constant_parity hk hd ev top balanced z
    have p1:=p r01; have p2:=p r10; have p3:=p r11
    have cases : D.a z=2 ∨ D.a z=4 ∨ D.a z=6 := by omega
    rcases cases with h|h|h
    · have zt : D.signedGroup nuChar z=0 := by omega
      simp [zt,h]
    · have even : D.T z 0%2=0 := by
        by_contra! no
        have mem : z∈D.oddFibres := Finset.mem_filter.mpr ⟨nz,by omega⟩
        have := D.odd_cost hk hd ev top balanced mem; omega
      have signs' : D.signedGroup nuChar z=4 ∨ D.signedGroup nuChar z= -4 := by omega
      rcases signs' with g|g <;> norm_num [h,g]
    · have mem : z ∈ D.oddFibres := eq.symm ▸ (Finset.mem_filter.mpr ⟨nz,h⟩ : z∈A₆)
      have odd := (Finset.mem_filter.mp mem).2
      have zt : D.signedGroup nuChar z=0 := by omega
      simp [zt,h]
  have sum := Finset.sum_congr rfl row
  have cnt : (∑ z ∈ Nz,if D.a z=4 then (16:ℤ) else 0)=D.A 4*16 := by
    rw [← Finset.sum_filter]; simp [A]
  rw [cnt,counts.2.1] at sum
  have pow := D.square_off_zero hi nuChar
  change (∑ z ∈ Nz,(D.signedGroup nuChar z)^2)=_ at pow
  have imposs (v : ℤ) (e : 35*16=64*v-v^2) : False := by
    by_cases a : v≤10
    · nlinarith [mul_nonneg (show 0≤10-v by omega) (show 0≤54-v by omega)]
    by_cases b : v≥54
    · nlinarith [mul_nonneg (show 0≤v-54 by omega) (show 0≤v-10 by omega)]
    nlinarith [mul_nonneg (show 0≤v-11 by omega) (show 0≤53-v by omega)]
  exact imposs _ (sum.symm.trans pow)

end Binary57.BalancedChart
