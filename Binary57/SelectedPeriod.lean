import Binary57.ShortPeriods
import Binary57.EllipticChart

namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

private theorem four_six {n d N gap : ℕ} {C : BinaryCode n}
    (hk : rank C=6) (hd : HasMinDistanceAtLeast C d) (he : effective C≤N)
    (ev : ∀ x : C, 2 ∣ wt x.val)
    (except : ∀ x : C, wt x.val%4=2 → d+gap≤wt x.val)
    (budget : 32*N < 63*d+16*gap) (x : C) : 4 ∣ wt x.val := by
  let q := fun y : C => halfBit y.val
  have hc : Fintype.card C=64 := by
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=6 from hk]; decide
  by_contra h
  have hn : q x ≠ 0 := by
    intro hz
    have hh := congrArg ZMod.val hz
    simp only [q,halfBit,ZMod.val_natCast,ZMod.val_zero] at hh
    have := ev x
    change ¬ 4 ∣ hammingNorm x.val at h
    change 2 ∣ hammingNorm x.val at this
    omega
  have hm := minimum_mass 2 q (halfWeight_degree C ev) ⟨x,hn⟩
  rw [hc] at hm
  have pt (y : C) : gap*(q y).val + (if y=0 then 0 else d) ≤ wt y.val := by
    by_cases hy : y=0
    · simp [hy,q,halfBit,wt]
    rw [if_neg hy]
    have lo := hd _ y.property (fun e => hy (Subtype.ext e))
    have par := ev y
    by_cases bits : wt y.val%4=2
    · have hi := except y bits
      have eq : (q y).val=1 := by simp only [q,halfBit,ZMod.val_natCast]; change hammingNorm y.val%4=2 at bits; omega
      rw [eq,mul_one]; omega
    · have eq : (q y).val=0 := by
        simp only [q,halfBit,ZMod.val_natCast]
        change hammingNorm y.val%4≠2 at bits
        change 2 ∣ hammingNorm y.val at par
        omega
      simpa [eq] using lo
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => pt y)
  have constant : (∑ y : C, (if y=0 then 0 else d))=63*d := by
    have hset : (Finset.univ.filter fun y : C => ¬y=0)=Finset.univ.erase 0 := by ext; simp
    simp [Finset.sum_ite,hset,Finset.card_erase_of_mem,hc]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,constant] at le
  change gap*mass q+63*d≤_ at le
  have first := first_effective C
  rw [hk] at first
  have natfirst : 2*(∑ x : C,wt x.val)=64*effective C := by exact_mod_cast first
  have mass16 : 16 ≤ mass q := by omega
  have mul16 := Nat.mul_le_mul_left gap mass16
  nlinarith only [le,natfirst,he,budget,mul16]


 
theorem residual_four_18 {n} {C : BinaryCode n} (hk : rank C=6)
    (hd : HasMinDistanceAtLeast C 8) (he : effective C≤18)
    (ev : ∀ x : C,2∣wt x.val) : ∀ x : C,4∣wt x.val := by
  apply four_six (gap:=10) hk hd he ev _ (by decide)
  intro x mod4
  have nz : x.val≠0 := by rintro hx; simp [wt,hx] at mod4
  have lo := hd _ x.property nz
  change 8≤wt x.val at lo
  by_contra! bad
  have vals : wt x.val=10 ∨ wt x.val=14 := by omega
  rcases vals with h|h
  · exact no8_5_3 (residual_at_effective (k:=5) hk hd he x h (by decide) (by decide))
  · obtain ⟨K,k,_⟩ := residual_at_effective (k:=5) hk hd he x h (by decide) (by decide)
    have b := Submodule.finrank_le K
    rw [Module.finrank_fin_fun,show Module.finrank F K=5 from k] at b; omega

theorem short_root_period38 {n} {C : BinaryCode n} (hk : rank C=7)
    (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C,2∣wt x.val) (eff : effective C≤56)
    (c : C) (hr : c∈radical C) (w : wt c.val=38) (x : C) :
    heightParity (x+c).val=heightParity x.val := by
  obtain ⟨k,e,d,even⟩ := even_short_residual (lo:=8) hk hd ev eff hr w (by decide) (by decide) (by omega)
  have four := residual_four_18 k d e even ⟨puncture c.val C x,x,rfl⟩
  change 4∣wt (puncture c.val C x) at four
  have sums := projected_pair c x
  change wt x.val+wt (x+c).val=wt c.val+2*wt (puncture c.val C x) at sums
  have bit : halfBit c.val=1 := by unfold halfBit; rw [show hammingNorm c.val=38 from w]; decide
  have add := halfBit_add ev x c
  rw [hr x,bit,add_zero] at add
  have q := (by decide : ∀ a b : F,b=a+1 → a.val+b.val=1) _ _ add
  have a := four_height (ev x); have b := four_height (ev (x+c))
  change 4*height x.val=(wt x.val:ℤ)-28+2*(halfBit x.val).val at a
  change 4*height (x+c).val=(wt (x+c).val:ℤ)-28+2*(halfBit (x+c).val).val at b
  apply sub_eq_zero.mp
  change (height (x+c).val:F)-(height x.val:F)=0
  rw [← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]; omega

theorem short_nonsingular_good {n} {C : BinaryCode n} (hk : rank C=7)
    (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C,2∣wt x.val) (eff : effective C≤56)
    (c : C) (hr : c∈radical C) (nonsing : halfBit c.val=1) (top : wt c.val≤44) :
    wt c.val=26 ∨ ((wt c.val=30 ∨ wt c.val=38) ∧ ∀ x : C,heightParity (x+c).val=heightParity x.val) := by
  have nz : c.val≠0 := by rintro h; simp [h,halfBit] at nonsing
  have lo := hd _ c.property nz
  have val := congrArg ZMod.val nonsing
  simp only [halfBit,ZMod.val_natCast,ZMod.val_one] at val
  change 26≤wt c.val at lo; change wt c.val/2%2=1 at val
  obtain ⟨a,b⟩ := short_root_not_big hk hd ev eff c hr
  have even := ev c
  rcases (show wt c.val=26 ∨ wt c.val=30 ∨ wt c.val=38 by omega) with h|h|h
  · exact Or.inl h
  · exact Or.inr ⟨Or.inl h,short_root_period hk hd ev eff c hr h⟩
  · exact Or.inr ⟨Or.inr h,short_root_period38 hk hd ev eff c hr h⟩

end Binary57
