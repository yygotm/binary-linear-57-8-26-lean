import BinaryD26.HammingLift
import BinaryD26.Fibers

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

noncomputable def insideIndex {n m : ℕ} {C : BinaryCode n} (c : C)
    (h : wt c.val = m) : (inside c.val) ≃ Fin m :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]
    exact h)

noncomputable def insideMap {n m : ℕ} {C : BinaryCode n} (c : C)
    (h : wt c.val = m) : C →ₗ[F] Word m where
  toFun x i := x.val ((insideIndex c h).symm i).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem wt_partition {n m k : ℕ} {C : BinaryCode n} (c : C)
    (h : wt c.val = k) (l : wt c.val + m = n) (x : C) :
    wt x.val = wt (insideMap c h x) + wt (cut c l x) := by
  simp only [wt, norm_eq_sum]
  change (∑ i : Fin n, (x.val i).val) =
    (∑ i : Fin k, (x.val ((insideIndex c h).symm i).val).val) +
    (∑ i : Fin m, (x.val ((outsideIndex c l).symm i).val).val)
  rw [Equiv.sum_comp (insideIndex c h).symm (fun i => (x.val i.val).val),
    Equiv.sum_comp (outsideIndex c l).symm (fun i => (x.val i.val).val),
    Finset.sum_coe_sort (inside c.val) (fun i => (x.val i).val),
    Finset.sum_coe_sort (outside c.val) (fun i => (x.val i).val)]
  simp only [inside, outside, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : c.val j = 0 <;> simp [hj]

theorem inside_self {n m : ℕ} {C : BinaryCode n} (c : C)
    (h : wt c.val = m) : insideMap c h c = 1 := by
  funext i
  have hx := ((insideIndex c h).symm i).property
  exact (by decide : ∀ a : F, a ≠ 0 → a=1) _ (Finset.mem_filter.mp hx).2

def quotientFour : Word 4 →ₗ[F] Word 3 where
  toFun x i := x i.succ + x 0
  map_add' := by intro x y; ext i; simp only [Pi.add_apply]; abel
  map_smul' := by intro a x; ext i; simp [mul_add]

private theorem same_quotientFour : ∀ x y : Word 4,
    quotientFour x = quotientFour y → x = y ∨ x = y+1 := by decide

private theorem odd_quotientFour : ∀ y : Word 3, parityLin y ≠ 0 →
    ∃ x : Word 4, wt x = 1 ∧ quotientFour x = y := by decide

private theorem zero_of_subtype_word_zero {n : ℕ} {D : BinaryCode n} (x : D)
    (h : wt x.val ≠ 0) : x.val ≠ 0 := by
  intro z
  exact h (show wt x.val = 0 by rw [z]; exact hammingNorm_zero)

 
theorem lift_ones_inside {D : BinaryCode 11} (dd : HasMinDistanceAtLeast D 4)
    (d : D) (dw : wt d.val = 4) (l : wt d.val + 7 = 11)
    (hh : rank (cut d l).range = 4) (hd : HasMinDistanceAtLeast (cut d l).range 3)
    (inter : ∀ x y : D, wt x.val = 4 → wt y.val = 4 → overlap x.val y.val = 2 → x = y)
    (x : D) (hx : cut d l x = 1) :
    insideMap d dw x = 0 ∨ insideMap d dw x = 1 := by
  let B := insideMap d dw
  let p := (cut d l).rangeRestrict
  let H := (cut d l).range
  let g := quotientFour.comp B
  have onto : Function.Surjective p := by rintro ⟨_, y, rfl⟩; exact ⟨y,rfl⟩
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let f := g.comp s
  have sec (y : H) : p (s y) = y := DFunLike.congr_fun hs y
  have zeroP : p d = 0 := by
    apply Subtype.ext
    change cut d l d = 0
    apply hammingNorm_eq_zero.mp
    rw [show hammingNorm (cut d l d) = _ from cut_weight d l d, self_puncture d]
    exact hammingNorm_zero
  have zeroG : g d = 0 := by
    change quotientFour (insideMap d dw d) = 0
    rw [inside_self]
    decide
  have kernel : p.ker = Submodule.span F {d} := by
    rw [← cut_ker dd d (by omega) l]
    ext y
    exact ⟨fun hy => congrArg Subtype.val hy, fun hy => Subtype.ext hy⟩
  have feq (z : D) : f (p z) = g z := by
    have h : s (p z) - z ∈ p.ker := by
      change p (s (p z) - z) = 0
      rw [map_sub, sec, sub_self]
    rw [kernel, Submodule.mem_span_singleton] at h
    obtain ⟨a, ha⟩ := h
    have he := congrArg g ha
    rw [map_smul, zeroG, smul_zero, map_sub] at he
    exact sub_eq_zero.mp he.symm
  have adjust (y : H) (v : Word 4) (hv : f y = quotientFour v) :
      ∃ z : D, p z = y ∧ B z = v := by
    have hp : g (s y) = quotientFour v := hv
    rcases same_quotientFour (B (s y)) v hp with hb | hb
    · exact ⟨s y, sec y, hb⟩
    · refine ⟨s y+d, ?_, ?_⟩
      · rw [map_add, sec, zeroP, add_zero]
      · rw [map_add, hb, show B d = 1 from inside_self d dw, add_assoc]
        have h : (1 : Word 4)+1=0 := by decide
        rw [h, add_zero]
  have partition (y : D) : wt y.val = wt (B y) + wt (p y).val := wt_partition d dw l y
  have noKer3 (y : H) (hy : wt y.val = 3) (hz : f y = 0) : False := by
    obtain ⟨z, hp, hb⟩ := adjust y 0 (by rw [hz, map_zero])
    have h := partition z
    rw [hp, hb, hy, show wt (0 : Word 4) = 0 from hammingNorm_zero] at h
    have lo := dd _ z.property (zero_of_subtype_word_zero z (by omega))
    change 4 ≤ wt z.val at lo
    omega
  let j : H := ⟨1, hamming7_ones hh hd⟩
  have hj : j.val = 1 := rfl
  have both_even (a b : H) (hab : a ≠ b)
      (ha : wt a.val = 3 ∧ wt b.val = 3 ∨ wt a.val = 4 ∧ wt b.val = 4) :
      wt (a+b).val = 4 := by
    have hn := add_ne_zero_of_ne hab
    have hn' : wt (a+b).val ≠ 0 := fun hz => hn (hammingNorm_eq_zero.mp hz)
    have hp : parityLin (a+b).val = 0 := by
      rw [Submodule.coe_add, map_add, parityLin_eq a.val, parityLin_eq b.val]
      rcases ha with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> decide
    have hw := hamming7_weights hd j hj (a+b)
    have he := (ZMod.natCast_eq_zero_iff _ _).mp ((parityLin_eq (a+b).val).symm.trans hp)
    change 2 ∣ wt (a+b).val at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    omega
  have noShare (a b : H) (ha : wt (a+b).val = 4) (v : Word 4)
      (z w : D) (pz : p z=a) (pw : p w=b)
      (bz : B z=v) (bw : B w=v) (wz : wt z.val = 4) (ww : wt w.val = 4) : a = b := by
    have add_part := partition (z+w)
    have vv : v + v = 0 := by funext i; exact CharTwo.add_self_eq_zero _
    rw [map_add B, map_add p, bz, bw, pz, pw, vv, ha,
      show wt (0 : Word 4) = 0 from hammingNorm_zero] at add_part
    have hadd := weight_add z.val w.val
    change wt (z+w).val + 2*overlap z.val w.val = wt z.val + wt w.val at hadd
    have hov : overlap z.val w.val = 2 := by omega
    simpa [pz,pw] using congrArg p (inter z w wz ww hov)
  have oneKer4 (a b : H) (ha : wt a.val = 4) (hb : wt b.val = 4)
      (fa : f a = 0) (fb : f b = 0) : a = b := by
    by_contra ne
    obtain ⟨z, pz, bz⟩ := adjust a 0 (by rw [fa, map_zero])
    obtain ⟨w, pw, bw⟩ := adjust b 0 (by rw [fb, map_zero])
    have wz := partition z
    have ww := partition w
    rw [bz,pz,ha,show wt (0 : Word 4) = 0 from hammingNorm_zero,zero_add] at wz
    rw [bw,pw,hb,show wt (0 : Word 4) = 0 from hammingNorm_zero,zero_add] at ww
    exact ne (noShare a b (both_even a b ne (Or.inr ⟨ha,hb⟩)) 0 z w pz pw bz bw wz ww)
  have noOddFiber (a b : H) (ha : wt a.val = 3) (hb : wt b.val = 3)
      (eq : f a = f b) (odd : parityLin (f a) ≠ 0) : a = b := by
    by_contra ne
    obtain ⟨v, hv, vq⟩ := odd_quotientFour (f a) odd
    obtain ⟨z,pz,bz⟩ := adjust a v vq.symm
    obtain ⟨w,pw,bw⟩ := adjust b v (eq.symm.trans vq.symm)
    have wz := partition z
    have ww := partition w
    rw [bz,pz,ha,hv] at wz
    rw [bw,pw,hb,hv] at ww
    exact ne (noShare a b (both_even a b ne (Or.inl ⟨ha,hb⟩)) v z w pz pw bz bw wz ww)
  have hjf := hamming_map_ones_zero hh hd j hj f (fun y hy h => noKer3 y hy h) oneKer4 noOddFiber
  have hpx : p x = j := Subtype.ext hx
  have g0 := feq x
  rw [hpx,hjf] at g0
  have qeq : quotientFour (B x) = quotientFour 0 := by rw [map_zero]; exact g0.symm
  simpa using same_quotientFour (B x) 0 qeq

end BinaryD26
