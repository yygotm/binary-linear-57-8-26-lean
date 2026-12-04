import Binary57.ResidualFour
import Binary57.WeightBounds

namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

theorem root_period {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C, 2 ∣ wt x.val) {c : C} (hr : c ∈ radical C)
    (hq : wt c.val%4=2) (top : wt c.val≤48) (x : C) :
    heightParity (x+c).val = heightParity x.val := by
  have weights := nonsingular_root_weights hk hd ev hr hq top
  change wt c.val=30 ∨ wt c.val=38 at weights
  let R := (puncture c.val C).range
  have nc : c ≠ 0 := by rintro rfl; simp [wt] at hq
  have dim := residual_dimension hd c nc (by change wt c.val < _; omega)
  have rk : rank R=7 := by change Module.finrank F C=8 at hk; dsimp only [R,rank]; omega
  have re (y : R) : 2 ∣ wt y.val := by
    obtain ⟨z,hz⟩ := y.property
    rw [← hz]; exact even_residual_of_radical ev hr z
  have off := effective_residual c
  have cap := effective_le C
  change effective R + wt c.val ≤ effective C at off
  have dist := residual_distance hd c
  change HasMinDistanceAtLeast R (26-wt c.val/2) at dist
  have four : ∀ y : R, 4 ∣ wt y.val := by
    rcases weights with w|w
    · apply residual_four_27 rk _ (by omega) re
      intro y hy hn
      have lo := dist y hy hn
      have parity := re ⟨y,hy⟩
      change 2 ∣ hammingNorm y at parity
      omega
    · apply residual_four_19 rk _ (by omega) re
      intro y hy hn
      have lo := dist y hy hn
      have parity := re ⟨y,hy⟩
      change 2 ∣ hammingNorm y at parity
      omega
  have div4 := four ⟨puncture c.val C x,x,rfl⟩
  change 4 ∣ wt (puncture c.val C x) at div4
  have sums := projected_pair c x
  change wt x.val + wt (x+c).val = wt c.val + 2*wt (puncture c.val C x) at sums
  have add := halfBit_add ev x c
  have cq : halfBit c.val=1 := by
    apply ZMod.val_injective; simp only [halfBit,ZMod.val_natCast,ZMod.val_one]
    change hammingNorm c.val%4=2 at hq; omega
  rw [hr x,cq,add_zero] at add
  have pair := (by decide : ∀ a b : F,a=b+1 → a.val+b.val=1) _ _ add
  have ha := four_height (ev x)
  have hb := four_height (ev (x+c))
  change 4*height x.val=(wt x.val:ℤ)-28+2*(halfBit x.val).val at ha
  change 4*height (x+c).val=(wt (x+c).val:ℤ)-28+2*(halfBit (x+c).val).val at hb
  have hmod : 2 ∣ height (x+c).val-height x.val := by omega
  apply sub_eq_zero.mp
  change (height (x+c).val:F)-(height x.val:F)=0
  rw [← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hmod

theorem nonsingular_root_exists {C : BinaryCode 57} (hk : rank C=8)
    (ev : ∀ x : C, 2 ∣ wt x.val) (balanced : delta C=128) :
    ∃ c : C,c ∈ radical C ∧ halfBit c.val=1 := by
  let e := coordinates C hk
  let Q := codeForm e ev
  have hz : Q.delta=128 := (delta_coordinates e ev).trans balanced
  have hnon : Q.onRad≠0 := by
    rcases Q.counts with h|h
    · exact h.2.1
    · obtain ⟨_,h⟩ := h; omega
  obtain ⟨a,ha⟩ : ∃ a : Q.rad,Q.onRad a≠0 := by
    by_contra! h; exact hnon (LinearMap.ext h)
  have qr : halfBit (e a.val).val=1 := (by decide : ∀ s : F,s≠0 → s=1) _ ha
  refine ⟨e a.val,?_,qr⟩
  intro y
  obtain ⟨z,rfl⟩ := e.surjective y
  have eq := code_polar e ev z a.val
  rw [overlap_mod] at eq
  change dot z (Q.B a.val)=dot (e z).val (e a.val).val at eq
  rw [show Q.B a.val=0 from a.property] at eq
  simpa [dot] using eq.symm

theorem radical_period {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C, 2 ∣ wt x.val) (top : ∀ x : C,wt x.val≤48) (balanced : delta C=128)
    {c : C} (hr : c ∈ radical C) (x : C) : heightParity (x+c).val=heightParity x.val := by
  have step (a : C) (ha : a ∈ radical C) (hq : halfBit a.val=1) (y : C) :
      heightParity (y+a).val=heightParity y.val := by
    apply root_period hk hd ev ha _ (top a)
    have hv := congrArg ZMod.val hq
    simp only [halfBit,ZMod.val_natCast,ZMod.val_one] at hv
    have he := ev a
    change 2 ∣ hammingNorm a.val at he
    change hammingNorm a.val%4=2; omega
  rcases (by decide : ∀ s : F,s=0 ∨ s=1) (halfBit c.val) with h|h
  · obtain ⟨a,ha,qa⟩ := nonsingular_root_exists hk ev balanced
    have qc := halfBit_add ev c a
    rw [h,qa,ha c] at qc
    have hz : a+a=0 := Subtype.ext ((CodeArithmetic.add_eq_zero_iff_eq a.val a.val).2 rfl)
    calc
      _ = heightParity (x+(c+a)+a).val := by rw [add_assoc,add_assoc,hz,add_zero]
      _ = heightParity (x+(c+a)).val := step a ha qa _
      _ = heightParity x.val := step _ ((radical C).add_mem hr ha) (by simpa using qc) _
  · exact step c hr h x

end Binary57
