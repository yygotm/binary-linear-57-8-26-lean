import BinaryD26.Flag36
import BinaryD26.Inside36

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open Binary60.Distance14 (residual_exists)
open scoped BigOperators Classical
set_option maxRecDepth 4096

theorem cut_at_coord {n m : ℕ} {C : BinaryCode n}
    (c : C) (l : wt c.val + m = n) (x : C) (i : outside c.val) :
    cut c l x (outsideIndex c l i) = x.val i.val := by
  change x.val ((outsideIndex c l).symm (outsideIndex c l i)).val = _
  rw [Equiv.symm_apply_apply]

theorem cut_weight_overlap {n m : ℕ} {C : BinaryCode n} (c x : C)
    (l : wt c.val + m = n) : wt (cut c l x) + overlap x.val c.val = wt x.val := by
  have h1 := cut_pair c l x
  have h2 := weight_add x.val c.val
  change wt (x.val+c.val) + 2 * overlap x.val c.val = wt x.val + wt c.val at h2
  omega

 
def ThirdGood (R : BinaryCode 19) : Prop :=
  ∀ (r : R) (_ : wt r.val = 8) (l : wt r.val + 11 = 19)
    (d : (cut r l).range) (_ : wt d.val = 4) (m : wt d.val + 7 = 11),
    HasMinDistanceAtLeast (cut d m).range 3

theorem inter_weight_four {R : BinaryCode 19} (hg : ThirdGood R)
    (r : R) (hr : wt r.val = 8) (l : wt r.val + 11 = 19)
    (x y : (cut r l).range) (hx : wt x.val = 4) (hy : wt y.val = 4)
    (h : overlap x.val y.val = 2) : x = y := by
  have m : wt y.val + 7 = 11 := by omega
  have dist := hg r hr l y hy m
  have eq := cut_weight_overlap y x m
  have wt2 : wt (cut y m x) = 2 := by omega
  have hn : cut y m x ≠ 0 := fun h => by simp [h, wt] at wt2
  have lb := dist _ ⟨x,rfl⟩ hn
  change 3 ≤ wt (cut y m x) at lb
  omega

theorem lift_eights {R : BinaryCode 19} (hd : HasMinDistanceAtLeast R 8)
    (r s : R) (hr : wt r.val = 8) (l : wt r.val + 11 = 19)
    (hs : wt (cut r l s) = 4) : wt s.val = 8 ∧ wt (r+s).val = 8 := by
  have sn : s ≠ 0 := by rintro rfl; simp [wt] at hs
  have ne : s ≠ r := by
    rintro rfl
    rw [cut_weight, self_puncture] at hs
    simp [wt] at hs
  have lo := hd _ s.property (fun h => sn (Subtype.ext h))
  have hi := hd _ (R.add_mem s.property r.property) (add_ne_zero_of_ne ne)
  have eq := cut_pair r l s
  change 8 ≤ wt s.val at lo
  change 8 ≤ wt (s+r).val at hi
  change wt s.val + wt (s+r).val = wt r.val + 2 * wt (cut r l s) at eq
  rw [add_comm r s]
  constructor <;> omega

theorem common_ones_cut {R : BinaryCode 19} (r s x : R)
    (l : wt r.val + 11 = 19)
    (d : (cut r l).range) (ed : cut r l s = d.val)
    (m : wt d.val + 7 = 11)
    (y : (cut r l).range) (ey : cut r l x = y.val) :
    cut d m y = 1 ↔ ∀ i : Fin 19, r.val i = 0 → s.val i = 0 → x.val i = 1 := by
  constructor
  · intro h i hr hs
    let I : outside r.val := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
    let j := outsideIndex r l I
    have hdj : d.val j = s.val i := by
      rw [← ed]
      exact cut_at_coord r l s I
    have hyj : y.val j = x.val i := by
      rw [← ey]
      exact cut_at_coord r l x I
    let J : outside d.val := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj.trans hs⟩⟩
    have h := congrFun h (outsideIndex d m J)
    rw [cut_at_coord d m y J] at h
    exact hyj.symm.trans h
  · intro h
    funext k
    let J := (outsideIndex d m).symm k
    let I := (outsideIndex r l).symm J.val
    have hr : r.val I.val = 0 := (Finset.mem_filter.mp I.property).2
    have hd : d.val J.val = 0 := (Finset.mem_filter.mp J.property).2
    have hs : s.val I.val = 0 := (congrFun ed J.val).trans hd
    have he := congrFun ey J.val
    exact he.symm.trans (h I.val hr hs)

theorem uniform_block36 {R : BinaryCode 19} (hk : rank R = 6) (hd : HasMinDistanceAtLeast R 8)
    (hg : ThirdGood R) (r s x : R) (hr : wt r.val = 8) (hs : wt s.val = 8) (hrs : wt (r+s).val = 8)
    (l : wt r.val + 11 = 19)
    (hx : ∀ i : Fin 19, r.val i = 0 → s.val i = 0 → x.val i = 1) :
    (∃ a : F, ∀ i : Fin 19, r.val i = 0 → s.val i ≠ 0 → x.val i = a) ∧
      (wt (cut r l x) = 7 ∨ wt (cut r l x) = 11) := by
  let D := (cut r l).range
  have rn : r ≠ 0 := by rintro rfl; simp [wt] at hr
  have hD : rank D = 5 := cut_rank hk hd r rn (by omega) l
  have distD : HasMinDistanceAtLeast D 4 := by
    have h := cut_dist hd r l
    rw [hr] at h
    exact h
  let d : D := ⟨cut r l s, s, rfl⟩
  let y : D := ⟨cut r l x, x, rfl⟩
  have ps := cut_pair r l s
  have dw : wt d.val = 4 := by
    change wt s.val + wt (s+r).val = wt r.val + 2 * wt d.val at ps
    rw [add_comm s r] at ps
    omega
  have dn : d ≠ 0 := by intro h; rw [h] at dw; simp [wt] at dw
  have m : wt d.val + 7 = 11 := by omega
  have hH : rank (cut d m).range = 4 := cut_rank hD distD d dn (by omega) m
  have distH := hg r hr l d dw m
  have ones : cut d m y = 1 := (common_ones_cut r s x l d rfl m y rfl).mpr hx
  have hb := lift_ones_inside distD d dw m hH distH (inter_weight_four hg r hr l) y ones
  have partition := wt_partition d dw m y
  rw [ones, weight_ones] at partition
  have preserve (a : F) (ha : insideMap d dw y = fun _ => a) :
      ∀ i : Fin 19, r.val i = 0 → s.val i ≠ 0 → x.val i = a := by
    intro i hi hs
    let I : outside r.val := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    let j := outsideIndex r l I
    have eqd : d.val j = s.val i := cut_at_coord r l s I
    have eqy : y.val j = x.val i := cut_at_coord r l x I
    let J : inside d.val := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hz => hs (eqd.symm.trans hz)⟩⟩
    have hh := congrFun ha (insideIndex d dw J)
    change y.val ((insideIndex d dw).symm (insideIndex d dw J)).val = a at hh
    rw [Equiv.symm_apply_apply] at hh
    exact eqy.symm.trans hh
  rcases hb with h | h
  · refine ⟨⟨0,preserve 0 h⟩, Or.inl ?_⟩
    rw [h, show wt (0 : Word 4) = 0 from hammingNorm_zero, zero_add] at partition
    exact partition
  · refine ⟨⟨1,preserve 1 h⟩, Or.inr ?_⟩
    rw [h, weight_ones] at partition
    exact partition

 
theorem no_residual36 {R : BinaryCode 19} (hk : rank R = 6)
    (hd : HasMinDistanceAtLeast R 8) (hg : ThirdGood R) : False := by
  obtain ⟨r,hr⟩ := exists_weight_eq hk hd (by decide)
  have rn : r ≠ 0 := by rintro rfl; simp [wt] at hr
  have l : wt r.val + 11 = 19 := by omega
  let D := (cut r l).range
  have hD : rank D = 5 := cut_rank hk hd r rn (by omega) l
  have distD : HasMinDistanceAtLeast D 4 := by
    have h := cut_dist hd r l
    rw [hr] at h
    exact h
  obtain ⟨d,dw⟩ := exists_weight_eq hD distD (by decide)
  have m : wt d.val + 7 = 11 := by omega
  have dn : d ≠ 0 := by rintro rfl; simp [wt] at dw
  have hH : rank (cut d m).range = 4 := cut_rank hD distD d dn (by omega) m
  have distH := hg r hr l d dw m
  obtain ⟨s,es⟩ := d.property
  have hs : wt (cut r l s) = 4 := es ▸ dw
  obtain ⟨hs,hrs⟩ := lift_eights hd r s hr l hs
  obtain ⟨y,ey⟩ := hamming7_ones hH distH
  obtain ⟨x,ex⟩ := y.property
  have hx := (common_ones_cut r s x l d es m y ex).mp ey
  have lr : wt s.val + 11 = 19 := by omega
  have hsr : wt (s+r).val = 8 := by rwa [add_comm]
  obtain ⟨⟨b, hb⟩,_⟩ := uniform_block36 hk hd hg r s x hr hs hrs l hx
  obtain ⟨⟨a, ha⟩,_⟩ := uniform_block36 hk hd hg s r x hs hr hsr lr (fun i hi hj => hx i hj hi)
  let z := x + a • r + b • s
  have keep (i : Fin 19) (hi : (r+s).val i ≠ 0) : z.val i = 0 := by
    have bit : ∀ ri si xi a b : F, ri+si ≠ 0 →
        (ri=0 → si≠0 → xi=b) → (si=0 → ri≠0 → xi=a) →
        xi + a*ri + b*si = 0 := by decide
    exact bit _ _ _ a b hi (hb i) (ha i)
  have allOne (i : Fin 19) (hi : (r+s).val i = 0) (hj : r.val i = 0) : z.val i = 1 := by
    have hk : s.val i = 0 := by
      change r.val i + s.val i = 0 at hi
      rwa [hj, zero_add] at hi
    have h := hx i hj hk
    change x.val i + a*r.val i + b*s.val i = 1
    simp [hj, hk, h]
  have htr : wt ((r+s)+r).val = 8 := by
    have eq : (r+s)+r = s := by
      apply Subtype.ext
      funext i
      have bit : ∀ a b : F, a+b+a=b := by decide
      exact bit _ _
    rwa [eq]
  have ls : wt (r+s).val + 11 = 19 := by omega
  obtain ⟨_, hz⟩ := uniform_block36 hk hd hg (r+s) r z hrs hr htr ls allOne
  have eqz : wt (cut (r+s) ls z) = wt z.val := by
    rw [cut_weight]
    have eq : puncture (r+s).val R z = z.val := by
      funext i
      change (if (r+s).val i = 0 then z.val i else 0) = z.val i
      split_ifs with h
      · rfl
      · exact (keep i h).symm
    rw [eq]
  rw [eqz] at hz
  rcases hz with hw | hw
  · have lo := hd _ z.property (fun h => by simp [h,wt] at hw)
    change 8 ≤ wt z.val at lo
    omega
  · exact no_8_5_3 (residual_exists (k := 5) hk hd z hw (by decide) (by decide))

theorem exclude36 {C : BinaryCode 55} (hk : rank C = 7)
    (hd : HasMinDistanceAtLeast C 26) (a : C) : wt a.val ≠ 36 := by
  intro ha
  have hn : a ≠ 0 := by rintro rfl; simp [wt] at ha
  have l : wt a.val + 19 = 55 := by omega
  have rk : rank (cut a l).range = 6 := cut_rank hk hd a hn (by omega) l
  have dm : HasMinDistanceAtLeast (cut a l).range 8 := by
    have h := cut_dist hd a l
    rw [ha] at h
    exact h
  exact no_residual36 rk dm (third_residual_dist36 hd a ha l)

end BinaryD26
