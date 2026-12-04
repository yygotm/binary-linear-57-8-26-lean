import Binary57.ResidualFour
import Binary57.Moments57
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Distance14 (ball_bound residual_exists)
open scoped BigOperators Classical
set_option maxRecDepth 4096

theorem no8_5_3 : NoCode 8 5 3 := by
  rintro ⟨C,k,d⟩; change rank C=5 at k; have h := ball_bound C d; rw [k] at h; norm_num at h

theorem no14_6_6 : NoCode 14 6 6 := by
  rintro ⟨C,k,d⟩
  obtain ⟨x,w⟩ := min_at_griesmer k d (by decide)
  exact no8_5_3 (residual_exists (k:=5) k d x w (by decide) (by decide))

theorem no12_5_5 : NoCode 12 5 5 := by
  rintro ⟨C,k,d⟩
  let f := (extendParity (n:=12)).comp C.subtype
  have inj : Function.Injective f := by
    intro a b h; exact Subtype.ext (funext fun j => congrFun h j.succ)
  let E := f.range
  have er : rank E=5 := (LinearMap.finrank_range_of_inj inj).trans k
  have ed : HasMinDistanceAtLeast E 6 := by
    rintro _ ⟨a,rfl⟩ ha
    have := d _ a.property (fun e => ha ((show a=0 from Subtype.ext e) ▸ map_zero f))
    change 6 ≤ hammingNorm (extendParity a.val); rw [extend_weight]; omega
  have even (x : E) : 2∣wt x.val := by
    obtain ⟨a,e⟩ := x.property; rw [← e]
    change 2∣hammingNorm (extendParity a.val); rw [extend_weight]; omega
  have eff := griesmer E 6 ed
  change g (rank E) 6≤_ at eff; rw [er] at eff
  have hf := full_of_effective (C:=E) (by have := effective_le E; norm_num [g] at eff; omega)
  have hi : Function.Injective (column E) := by
    intro i j eq
    by_contra ne
    have h := shorten_bound er ed {i} {i,j} (by
      intro x p hp; obtain ⟨hx,s⟩ := mem_shorten.mp x.property
      have zi := s i (Finset.mem_singleton_self _)
      have zj : x.val j=0 := (DFunLike.congr_fun eq (⟨x.val,hx⟩:E)).symm.trans zi
      rcases Finset.mem_insert.mp hp with rfl|q
      · exact zi
      · exact (Finset.mem_singleton.mp q) ▸ zj)
    simp [ne,g] at h
  have vals (x : E) : wt x.val=0 ∨ wt x.val=6 ∨ wt x.val=8 ∨ wt x.val=12 := by
    by_cases nz : x=0
    · left; simp [nz,wt]
    have lo := ed _ x.property (fun e => nz (Subtype.ext e))
    have ub := (weight_le_effective x).trans (effective_le E)
    have par := even x
    have no : wt x.val≠10 := by
      intro w
      obtain ⟨K,r,_⟩ := residual_exists (k:=4) er ed x w (by decide) (by decide)
      have b := Submodule.finrank_le K
      change Module.finrank F K=4 at r
      rw [Module.finrank_fin_fun,r] at b; omega
    change 6 ≤ wt x.val at lo
    change wt x.val ≤ 13 at ub; omega
  have card : Fintype.card E=32 := by rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F E=5 from er]; decide
  obtain ⟨s1,s2,_⟩ := raw_moments E hf hi
  have inst : f.fintypeRange = Subtype.fintype (Membership.mem E) := Subsingleton.elim _ _
  rw [← inst] at s1 s2
  dsimp only at s1 s2
  rw [er] at s1 s2; norm_num1 at s1 s2
  let p := fun x : E => ((wt x.val:ℤ)-6)*((wt x.val:ℤ)-8)
  have pol (x : E) : p x=(wt x.val:ℤ)^2-14*(wt x.val:ℤ)+48 := by dsimp [p]; ring
  have su : (∑ x,p x)=80 := by
    simp_rw [pol]; rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul]
    change 2*∑ x : E,(wt x.val:ℤ)=_ at s1
    change 4*∑ x : E,(wt x.val:ℤ)^2=_ at s2
    norm_num1
    omega
  have point (x : E) : (24:ℤ) ∣ p x := by
    rcases vals x with h|h|h|h <;> norm_num [p,h]
  have divides := Finset.dvd_sum (s:=Finset.univ) (fun x _ => point x)
  rw [su] at divides; norm_num at divides

theorem no22_6_10 : NoCode 22 6 10 := by
  rintro ⟨C,k,d⟩
  obtain ⟨x,w⟩ := min_at_griesmer k d (by decide)
  exact no12_5_5 (residual_exists (k:=5) k d x w (by decide) (by decide))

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


theorem residual_four_26 {n} {C : BinaryCode n} (hk : rank C=6)
    (hd : HasMinDistanceAtLeast C 12) (he : effective C≤26)
    (ev : ∀ x : C,2 ∣ wt x.val) : ∀ x : C,4 ∣ wt x.val := by
  apply four_six (gap:=14) hk hd he ev _ (by decide)
  intro x mod4
  have hn : x.val≠0 := by rintro hx; simp [wt,hx] at mod4
  have lo := hd _ x.property hn
  change 12≤wt x.val at lo
  by_contra! bad
  have vals : wt x.val=14 ∨ wt x.val=18 ∨ wt x.val=22 := by omega
  rcases vals with h|h|h
  · exact no12_5_5 (residual_at_effective (k:=5) hk hd he x h (by decide) (by decide))
  · exact no8_5_3 (residual_at_effective (k:=5) hk hd he x h (by decide) (by decide))
  · obtain ⟨K,k,_⟩ := residual_at_effective (k:=5) hk hd he x h (by decide) (by decide)
    have b := Submodule.finrank_le K
    rw [Module.finrank_fin_fun,show Module.finrank F K=5 from k] at b; omega

end Binary57
