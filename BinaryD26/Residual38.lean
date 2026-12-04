import BinaryD26.Duplicates

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open Binary60.Distance14 (residual_exists)
open scoped BigOperators Classical
set_option maxRecDepth 4096

def weights17 : Finset ℕ := {0,7,8,11,12,15,16}

def limit38 (r : ℕ) : ℤ :=
  if r=0 then 15 else if r=11 then 3 else if r=12 then 10 else if r=15 then 21
  else if r=16 then 22 else 0

private theorem weights_18_6_8 {D : BinaryCode 18} (hr : rank D = 6)
    (hd : HasMinDistanceAtLeast D 8) (even : ∀ x : D, 2 ∣ wt x.val) (x : D) :
    wt x.val ∈ ({0,8,12,16} : Finset ℕ) := by
  by_cases hx : x = 0
  · simp [hx, wt]
  have hlo := hd _ x.property (fun z => hx (Subtype.ext z))
  change 8 ≤ wt x.val at hlo
  have hhi := wt_le_length x
  have h10 : ∀ y : D, wt y.val ≠ 10 := by
    intro y hw
    exact no_8_5_3 (residual_exists (k := 5) hr hd y hw (by decide) (by decide))
  have h14 : wt x.val ≠ 14 := by
    intro hw
    have hb := residual_exists (k := 5) hr hd x hw (by decide) (by decide)
    exact no_of_griesmer (by decide : 4 < g 5 1) hb
  have h18 : wt x.val ≠ 18 := by
    intro hw
    obtain ⟨y, hy⟩ := exists_weight_eq hr hd (by decide)
    have hx1 := full_weight_eq_ones hw
    have h := h10 (y+x)
    change wt (y.val+x.val) ≠ 10 at h
    rw [hx1] at h
    have comp := wt_add_ones y.val
    omega
  have hev := even x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hne := h10 x
  omega

 
noncomputable def parityEquiv {n : ℕ} (R : BinaryCode n) :
    R ≃ₗ[F] ((extendParity (n := n)).comp R.subtype).range :=
  LinearEquiv.ofInjective _ (by
    intro a b h
    exact Subtype.ext (funext fun i => congrFun h i.succ))

private theorem ext_rank_dist {R : BinaryCode 17} (hr : rank R = 6)
    (hd : HasMinDistanceAtLeast R 7) :
    let D := ((extendParity (n := 17)).comp R.subtype).range
    rank D = 6 ∧ HasMinDistanceAtLeast D 8 ∧ ∀ x : D, 2 ∣ wt x.val := by
  dsimp only
  let e := parityEquiv R
  have hr' := e.finrank_eq
  refine ⟨hr'.symm.trans hr, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩ hx
    have hlo := hd _ x.property (fun h => hx ((show x=0 from Subtype.ext h) ▸ map_zero _))
    change 8 ≤ hammingNorm (extendParity x.val)
    rw [extend_weight]
    omega
  · rintro ⟨_,x,rfl⟩
    change 2 ∣ hammingNorm (extendParity x.val)
    rw [extend_weight]
    omega

theorem weights_17_6_7 {R : BinaryCode 17} (hr : rank R = 6)
    (hd : HasMinDistanceAtLeast R 7) (x : R) : wt x.val ∈ weights17 := by
  obtain ⟨hk, hm, he⟩ := ext_rank_dist hr hd
  have h := weights_18_6_8 hk hm he (parityEquiv R x)
  change hammingNorm (extendParity x.val) ∈ ({0,8,12,16} : Finset ℕ) at h
  rw [extend_weight] at h
  change wt x.val + wt x.val % 2 ∈ ({0,8,12,16} : Finset ℕ) at h
  simp only [weights17, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  omega

private theorem bPairs_pos_extension {R : BinaryCode 17} (hp : 0 < bPairs R) :
    0 < bPairs ((extendParity (n := 17)).comp R.subtype).range := by
  obtain ⟨i, j, hne, he⟩ := (bPairs_pos_iff _).mp hp
  refine (bPairs_pos_iff _).mpr ⟨i.succ, j.succ, fun h => hne (Fin.succ_injective _ h), ?_⟩
  apply AddMonoidHom.ext
  rintro ⟨_, x, rfl⟩
  exact DFunLike.congr_fun he x

set_option maxHeartbeats 800000 in
 
theorem budget_17_6_7 {R : BinaryCode 17} (hr : rank R = 6)
    (hd : HasMinDistanceAtLeast R 7) :
    (∑ x : R, limit38 (wt x.val)) ≤ 113 ∨
      (bPairs R = 1 ∧ wordCount R 7 = 21 ∧ wordCount R 8 = 25 ∧
        wordCount R 11 = 10 ∧ wordCount R 12 = 6 ∧ wordCount R 15 = 1 ∧ wordCount R 16 = 0 ∧
        (∑ x : R, limit38 (wt x.val)) = 126) := by
   
  let D := ((extendParity (n := 17)).comp R.subtype).range
  let _ : Fintype D := Subtype.fintype (fun y => y ∈ D)
  let f (w : ℕ) := w + w%2
  let e := parityEquiv R
  obtain ⟨hk, hm, he⟩ := ext_rank_dist hr hd
  have fullD : full D := full_of_shorter_noCode hk hm (dim6_no_griesmer 8 (by decide) (by decide))
  have fullR := full_of_shorter_noCode hr hd (dim6_no_griesmer 7 (by decide) (by decide))
  have bd0 : 0 ≤ bPairs D := bPairs_nonneg D
  have bd1 : bPairs D ≤ 1 := bPairs_le_one hk hm (by decide) (by decide)
  have br0 := bPairs_nonneg R
  have brd : bPairs R ≤ bPairs D := by
    by_cases h : 0 < bPairs R
    · have hD := bPairs_pos_extension h
      change 0 < bPairs D at hD
      have hi := bPairs_le_one hr hd (by decide) (by decide)
      omega
    · omega
  have translate (g : ℕ → ℤ) :
      (∑ y : D, g (wt y.val)) = ∑ x : R, g (f (wt x.val)) := by
    calc
      _ = ∑ x : R, g (wt (e x).val) := (Equiv.sum_comp e.toEquiv (fun y => g (wt y.val))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        change g (hammingNorm (extendParity x.val)) = _
        rw [extend_weight]
  have hD1 := first_moment fullD
  have hD2 := second_moment fullD
  change 2 * (∑ y : D, (wt y.val : ℤ)) = (2 : ℤ)^(rank D) * 18 at hD1
  change 4 * (∑ y : D, (wt y.val : ℤ)^2) = (2 : ℤ)^(rank D) * (18^2 + 18 + 2*bPairs D) at hD2
  rw [translate (fun x => (x : ℤ)), hk] at hD1
  rw [translate (fun x => (x : ℤ)^2), hk] at hD2
  have support := weights_17_6_7 hr hd
  have h0 := count_total R weights17 support
  have h1 := first_on_weights fullR weights17 support
  have h2 := second_on_weights fullR weights17 support
  have hcost := sum_on_weights R weights17 support limit38
  change (∑ x : R, limit38 (wt x.val)) = _ at hcost
  have ff1 := sum_on_weights R weights17 support (fun w => (f w : ℤ))
  have ff2 := sum_on_weights R weights17 support (fun w => (f w : ℤ)^2)
  change (∑ x : R, (f (wt x.val) : ℤ)) = _ at ff1
  change (∑ x : R, (f (wt x.val) : ℤ)^2) = _ at ff2
  rw [ff1] at hD1
  rw [ff2] at hD2
  have expand (g : ℕ → ℤ) :
      ∑ i ∈ weights17, g i = g 0 + g 7 + g 8 + g 11 + g 12 + g 15 + g 16 := by
    simp [weights17, add_assoc]
  rw [expand, hr, count_zero] at h0 h1 h2
  rw [expand, count_zero] at hD1 hD2 hcost
  norm_num [f] at h0 h1 h2 hD1 hD2
  conv at hcost => rhs; norm_num [limit38]
  have d16 : (wordCount R 15 : ℤ) + wordCount R 16 = bPairs D := by omega
  have d12 : (wordCount R 11 : ℤ) + wordCount R 12 = 18 - 2*bPairs D := by omega
  have d8 : (wordCount R 7 : ℤ) + wordCount R 8 = 45 + bPairs D := by omega
  have odds : (wordCount R 7 : ℤ) + wordCount R 11 + wordCount R 15 = 32 := by omega
  have oddMoment : (wordCount R 11 : ℤ) + 2*wordCount R 15 = 12 + 4*(bPairs D-bPairs R) := by omega
  clear h0 h1 h2 hD1 hD2
  by_cases low : (∑ x : R, limit38 (wt x.val)) ≤ 113
  · exact Or.inl low
  · rw [hcost] at low
    have bD : bPairs D = 1 := by omega
    have bR : bPairs R = 1 := by omega
    refine Or.inr ⟨bR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | rw [hcost]; omega | omega

end BinaryD26
