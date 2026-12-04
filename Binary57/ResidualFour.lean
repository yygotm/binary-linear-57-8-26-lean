import Binary57.ResidualBounds
import Binary57.Polarization
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Distance14 (compressed no13)
open scoped BigOperators Classical
set_option maxRecDepth 4096

theorem first_effective {n} (C : BinaryCode n) :
    2*(∑ x : C,(wt x.val : ℤ)) = (2:ℤ)^rank C * effective C := by
  let e := LinearEquiv.ofInjective (compressMap C) (compress_injective C)
  have h := first_moment (compress_full C)
  have he := (LinearMap.finrank_range_of_inj (compress_injective C))
  rw [he] at h
  have s := Equiv.sum_comp e.toEquiv (fun x : (compressMap C).range => (wt x.val : ℤ))
  change (∑ x : C,(hammingNorm (compressMap C x):ℤ))=_ at s
  simp only [compress_weight] at s
  have inst : (compressMap C).fintypeRange = Subtype.fintype (Membership.mem (compressMap C).range) := Subsingleton.elim _ _
  rw [inst] at s
  exact (congrArg (fun z : ℤ => 2*z) s).trans h

theorem residual_at_effective {n k d N w : ℕ} {C : BinaryCode n}
    (hk : rank C=k+1) (hd : HasMinDistanceAtLeast C d) (he : effective C≤N)
    (x : C) (hx : wt x.val=w) (hp : 0<w) (hl : w<2*d) :
    ∃ E : BinaryCode (N-w), rank E=k ∧ HasMinDistanceAtLeast E (d-w/2) := by
  have hn : x≠0 := by rintro rfl; simp [wt] at hx; omega
  have dim := residual_dimension hd x hn (by change wt x.val < _; omega)
  have dist := residual_distance hd x
  change HasMinDistanceAtLeast _ (d-wt x.val/2) at dist
  rw [hx] at dist
  have off := effective_residual x
  change _+wt x.val ≤ _ at off
  exact compressed (by unfold rank at *; omega) dist (by omega)

theorem no5_6_1 : NoCode 5 6 1 := by
  rintro ⟨C,hk,hd⟩
  have g0 := (griesmer C 1 hd).trans (effective_le C)
  change Module.finrank F C=6 at hk
  rw [hk] at g0
  norm_num [g] at g0

 

theorem four_of_large_exceptions {n d N gap : ℕ} {C : BinaryCode n}
    (hk : rank C=7) (hd : HasMinDistanceAtLeast C d) (he : effective C≤N)
    (ev : ∀ x : C, 2 ∣ wt x.val)
    (except : ∀ x : C, wt x.val%4=2 → d+gap≤wt x.val)
    (budget : 64*N < 127*d+32*gap) (x : C) : 4 ∣ wt x.val := by
  let q := fun y : C => halfBit y.val
  have hc : Fintype.card C=128 := by
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=7 from hk]; decide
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
  have constant : (∑ y : C, (if y=0 then 0 else d))=127*d := by
    have hset : (Finset.univ.filter fun y : C => ¬y=0)=Finset.univ.erase 0 := by ext; simp
    simp [Finset.sum_ite,hset,Finset.card_erase_of_mem,hc]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,constant] at le
  change gap*mass q+127*d≤_ at le
  have first := first_effective C
  rw [hk] at first
  have natfirst : 2*(∑ x : C,wt x.val)=128*effective C := by exact_mod_cast first
  have mass32 : 32 ≤ mass q := by omega
  have mul32 := Nat.mul_le_mul_left gap mass32
  nlinarith only [le,natfirst,he,budget,mul32]

theorem residual_four_27 {n} {C : BinaryCode n} (hk : rank C=7)
    (hd : HasMinDistanceAtLeast C 12) (he : effective C≤27)
    (ev : ∀ x : C, 2 ∣ wt x.val) : ∀ x : C, 4 ∣ wt x.val := by
  apply four_of_large_exceptions (gap:=14) hk hd he ev _ (by decide)
  intro x mod4
  have hn : x.val≠0 := by rintro hx; simp [wt,hx] at mod4
  have lo := hd _ x.property hn
  change 12≤wt x.val at lo
  by_contra! bad
  have vals : wt x.val=14 ∨ wt x.val=18 ∨ wt x.val=22 := by omega
  rcases vals with h|h|h
  · exact no13 (residual_at_effective (k:=6) hk hd he x h (by decide) (by decide))
  · exact no9_6_3 (residual_at_effective (k:=6) hk hd he x h (by decide) (by decide))
  · exact no5_6_1 (residual_at_effective (k:=6) hk hd he x h (by decide) (by decide))

theorem residual_four_19 {n} {C : BinaryCode n} (hk : rank C=7)
    (hd : HasMinDistanceAtLeast C 8) (he : effective C≤19)
    (ev : ∀ x : C, 2 ∣ wt x.val) : ∀ x : C, 4 ∣ wt x.val := by
  apply four_of_large_exceptions (gap:=10) hk hd he ev _ (by decide)
  intro x mod4
  have hn : x.val≠0 := by rintro hx; simp [wt,hx] at mod4
  have lo := hd _ x.property hn
  change 8≤wt x.val at lo
  by_contra! bad
  have vals : wt x.val=10 ∨ wt x.val=14 := by omega
  rcases vals with h|h
  · exact no9_6_3 (residual_at_effective (k:=6) hk hd he x h (by decide) (by decide))
  · exact no5_6_1 (residual_at_effective (k:=6) hk hd he x h (by decide) (by decide))

end Binary57
