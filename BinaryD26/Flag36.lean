import BinaryD26.Average36
import BinaryD26.Fibers

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

theorem sum_outsideIndex {n m : ℕ} {C : BinaryCode n} (c : C) (len : wt c.val + m = n)
    {A : Type*} [AddCommMonoid A] (f : Fin n → A) :
    (∑ i : Fin m, f ((outsideIndex c len).symm i).val) =
      ∑ i : Fin n, if c.val i = 0 then f i else 0 := by
  rw [Equiv.sum_comp (outsideIndex c len).symm (fun i => f i.val)]
  rw [Finset.sum_coe_sort (outside c.val) f]
  simp only [outside, Finset.sum_filter]

theorem cut_three_weight {C : BinaryCode 55} (a b c x : C)
    (l₁ : wt a.val + 19 = 55)
    (r s : (cut a l₁).range) (eb : cut a l₁ b = r.val) (ec : cut a l₁ c = s.val)
    (l₂ : wt r.val + 11 = 19)
    (d : (cut r l₂).range) (es : cut r l₂ s = d.val)
    (l₃ : wt d.val + 7 = 11)
    (y : (cut a l₁).range) (ex : cut a l₁ x = y.val)
    (z : (cut r l₂).range) (ey : cut r l₂ y = z.val) :
    wt (cut d l₃ z) = commonZeroWeight a.val b.val c.val x.val := by
  let i₁ (j : Fin 19) := ((outsideIndex a l₁).symm j).val
  let i₂ (j : Fin 11) := ((outsideIndex r l₂).symm j).val
  let i₃ (j : Fin 7) := ((outsideIndex d l₃).symm j).val
  have dr (j : Fin 11) : d.val j = s.val (i₂ j) := (congrFun es j).symm
  have zr (j : Fin 11) : z.val j = y.val (i₂ j) := (congrFun ey j).symm
  have rr (j : Fin 19) : r.val j = b.val (i₁ j) := (congrFun eb j).symm
  have sr (j : Fin 19) : s.val j = c.val (i₁ j) := (congrFun ec j).symm
  have yr (j : Fin 19) : y.val j = x.val (i₁ j) := (congrFun ex j).symm
  rw [wt, norm_eq_sum]
  change (∑ j : Fin 7, (z.val (i₃ j)).val) = _
  rw [sum_outsideIndex d l₃ (fun j => (z.val j).val)]
  simp_rw [dr, zr]
  rw [sum_outsideIndex r l₂ (fun j => if s.val j = 0 then (y.val j).val else 0)]
  simp_rw [rr, sr, yr]
  rw [sum_outsideIndex a l₁ (fun j => if b.val j = 0 then (if c.val j = 0 then (x.val j).val else 0) else 0)]
  simp [commonZeroWeight, ite_and]

theorem weight8_lift {C : BinaryCode 55} (hd : HasMinDistanceAtLeast C 26)
    (a : C) (ha : wt a.val = 36) (len : wt a.val + 19 = 55)
    (b : C) (hb : wt (cut a len b) = 8) :
    wt b.val = 26 ∧ wt (b+a).val = 26 := by
  have hn : a ≠ 0 := by rintro rfl; simp [wt] at ha
  have pc : cut a len a = 0 := by
    apply hammingNorm_eq_zero.mp
    rw [show hammingNorm (cut a len a) = _ from cut_weight a len a, self_puncture a]
    exact hammingNorm_zero
  have h0 : b ≠ 0 := by rintro rfl; simp [wt] at hb
  have h1 : b ≠ a := by
    rintro rfl
    simp [pc, wt] at hb
  have lo := hd _ b.property (fun h => h0 (Subtype.ext h))
  have hi := hd _ (C.add_mem b.property a.property) (add_ne_zero_of_ne h1)
  have eq := cut_pair a len b
  change 26 ≤ wt b.val at lo
  change 26 ≤ wt (b+a).val at hi
  change wt b.val + wt (b+a).val = wt a.val + 2 * wt (cut a len b) at eq
  constructor <;> omega

 

theorem third_residual_dist36 {C : BinaryCode 55} (hd : HasMinDistanceAtLeast C 26)
    (a : C) (ha : wt a.val = 36) (l₁ : wt a.val + 19 = 55)
    (r : (cut a l₁).range) (hr : wt r.val = 8) (l₂ : wt r.val + 11 = 19)
    (d : (cut r l₂).range) (hD : wt d.val = 4) (l₃ : wt d.val + 7 = 11) :
    HasMinDistanceAtLeast (cut d l₃).range 3 := by
  obtain ⟨s, es⟩ := d.property
  obtain ⟨b, eb⟩ := r.property
  obtain ⟨c, ec⟩ := s.property
  have rdist : HasMinDistanceAtLeast (cut a l₁).range 8 := by
    have h := cut_dist hd a l₁
    rw [ha] at h
    exact h
  have s0 : s ≠ 0 := by rintro rfl; simp [← es, wt] at hD
  have sr : s ≠ r := by
    rintro rfl
    rw [← es, cut_weight, self_puncture] at hD
    simp [wt] at hD
  have lo := rdist _ s.property (fun h => s0 (Subtype.ext h))
  have hi := rdist _ ((cut a l₁).range.add_mem s.property r.property) (add_ne_zero_of_ne sr)
  have eq := cut_pair r l₂ s
  rw [es] at eq
  change 8 ≤ wt s.val at lo
  change 8 ≤ wt (s+r).val at hi
  change wt s.val + wt (s+r).val = wt r.val + 2 * wt d.val at eq
  have hs : wt s.val = 8 := by omega
  have hsr : wt (r+s).val = 8 := by
    rw [add_comm]
    omega
  have bcut : wt (cut a l₁ b) = 8 := eb ▸ hr
  have ccut : wt (cut a l₁ c) = 8 := ec ▸ hs
  have bccut : wt (cut a l₁ (b+c)) = 8 := by
    rw [map_add, eb, ec]
    exact hsr
  obtain ⟨hb, hba⟩ := weight8_lift hd a ha l₁ b bcut
  obtain ⟨hc, hca⟩ := weight8_lift hd a ha l₁ c ccut
  obtain ⟨hbc, hbca⟩ := weight8_lift hd a ha l₁ (b+c) bccut
  have ddist : HasMinDistanceAtLeast (cut r l₂).range 4 := by
    have h := cut_dist rdist r l₂
    rw [hr] at h
    exact h
  have lower : HasMinDistanceAtLeast (cut d l₃).range 2 := by
    have h := cut_dist ddist d l₃
    rw [hD] at h
    exact h
  intro w hw wn
  have hbound := lower w hw wn
  change 3 ≤ wt w
  change 2 ≤ wt w at hbound
  have neq : wt w ≠ 2 := by
    intro h
    obtain ⟨z, ez⟩ := hw
    obtain ⟨y, ey⟩ := z.property
    obtain ⟨x, ex⟩ := y.property
    have hcut := cut_three_weight a b c x l₁ r s eb ec l₂ d es l₃ y ex z ey
    rw [ez, h] at hcut
    exact no_two_on_common_zeros hd a b c ha hb hba hc hca hbc hbca x hcut.symm
  omega

end BinaryD26
