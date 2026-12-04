import Binary57.FrameSmall
import Binary57.RadicalPeriod
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

theorem even_short_residual {n d N w lo : ℕ} {C : BinaryCode n} (hk : rank C=7)
    (hd : HasMinDistanceAtLeast C d) (ev : ∀ x : C,2∣wt x.val) (eff : effective C≤N)
    {c : C} (hr : c∈radical C) (hw : wt c.val=w) (pos : 0<w) (lt : w<2*d)
    (round : ∀ k : ℕ,d-w/2≤k → 2∣k → lo≤k) :
    rank (puncture c.val C).range=6 ∧ effective (puncture c.val C).range≤N-w ∧
    HasMinDistanceAtLeast (puncture c.val C).range lo ∧ ∀ y : (puncture c.val C).range,2∣wt y.val := by
  have nz : c≠0 := by rintro rfl; simp [wt] at hw; omega
  have dim := residual_dimension hd c nz (by change wt c.val < _; omega)
  have off := effective_residual c
  change effective _+wt c.val≤effective C at off
  have d0 := residual_distance hd c
  change HasMinDistanceAtLeast _ (d-wt c.val/2) at d0
  rw [hw] at d0
  have even (y : (puncture c.val C).range) : 2∣wt y.val := by
    obtain ⟨x,e⟩ := y.property; rw [←e]; exact even_residual_of_radical ev hr x
  refine ⟨?_,by omega,fun y hy hn => round _ (d0 _ hy hn) (even ⟨y,hy⟩),even⟩
  change Module.finrank F C=7 at hk; unfold rank; omega

theorem short_root_not_big {n} {C : BinaryCode n} (hk : rank C=7)
    (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C,2∣wt x.val) (eff : effective C≤56)
    (c : C) (hr : c∈radical C) : wt c.val≠34 ∧ wt c.val≠42 := by
  constructor
  · intro w
    obtain ⟨k,e,d,_⟩ := even_short_residual (lo:=10) hk hd ev eff hr w (by decide) (by decide) (by omega)
    exact no22_6_10 (Binary60.Distance14.compressed k d e)
  · intro w
    obtain ⟨k,e,d,_⟩ := even_short_residual (lo:=6) hk hd ev eff hr w (by decide) (by decide) (by omega)
    exact no14_6_6 (Binary60.Distance14.compressed k d e)

theorem short_root_period {n} {C : BinaryCode n} (hk : rank C=7)
    (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C,2∣wt x.val) (eff : effective C≤56)
    (c : C) (hr : c∈radical C) (w : wt c.val=30) (x : C) :
    heightParity (x+c).val=heightParity x.val := by
  obtain ⟨k,e,d,even⟩ := even_short_residual (lo:=12) hk hd ev eff hr w (by decide) (by decide) (by omega)
  have four := residual_four_26 k d e even ⟨puncture c.val C x,x,rfl⟩
  change 4∣wt (puncture c.val C x) at four
  have sums := projected_pair c x
  change wt x.val+wt (x+c).val=wt c.val+2*wt (puncture c.val C x) at sums
  have bit : halfBit c.val=1 := by unfold halfBit; rw [show hammingNorm c.val=30 from w]; decide
  have add := halfBit_add ev x c
  rw [hr x,bit,add_zero] at add
  have q := (by decide : ∀ a b : F,a=b+1 → a.val+b.val=1) _ _ add
  have a := four_height (ev x); have b := four_height (ev (x+c))
  change 4*height x.val=(wt x.val:ℤ)-28+2*(halfBit x.val).val at a
  change 4*height (x+c).val=(wt (x+c).val:ℤ)-28+2*(halfBit (x+c).val).val at b
  apply sub_eq_zero.mp
  change (height (x+c).val:F)-(height x.val:F)=0
  rw [← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]; omega

end Binary57
