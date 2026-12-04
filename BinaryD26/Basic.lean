import Binary60.D14Reduction
import Binary58.Characters

namespace BinaryD26

open Binary58 BinaryBasics CodeArithmetic
open Binary60.Distance14 (ball_bound compressed residual_exists)
open scoped BigOperators Classical

 
theorem griesmer_length {n k d : ℕ} {C : BinaryCode n} (hk : rank C = k)
    (hd : HasMinDistanceAtLeast C d) : g k d ≤ n := by
  simpa only [hk] using (griesmer C d hd).trans (effective_le C)

theorem no_of_griesmer {n k d : ℕ} (h : n < g k d) : NoCode n k d := by
  rintro ⟨C, hk, hd⟩
  exact (not_lt_of_ge (griesmer_length hk hd)) h

theorem exists_weight_eq {n k d : ℕ} {C : BinaryCode n} (hk : rank C = k)
    (hd : HasMinDistanceAtLeast C d) (h : n < g k (d + 1)) :
    ∃ x : C, wt x.val = d := by
  by_contra! no
  have hd' : HasMinDistanceAtLeast C (d + 1) := by
    intro x hx hn
    have hmin := hd x hx hn
    have hne := no ⟨x, hx⟩
    change hammingNorm x ≠ d at hne
    omega
  exact (not_lt_of_ge (griesmer_length hk hd')) h

theorem full_at_griesmer {n k d : ℕ} {C : BinaryCode n} (hk : rank C = k)
    (hd : HasMinDistanceAtLeast C d) (h : g k d = n) : full C := by
  have hr := griesmer C d hd
  change g (rank C) d ≤ _ at hr
  rw [hk, h] at hr
  exact full_of_effective (le_antisymm (effective_le C) hr)

theorem wt_le_length {n : ℕ} {C : BinaryCode n} (x : C) : wt x.val ≤ n :=
  (weight_le_effective x).trans (effective_le C)

 
theorem puncture_one {n k d : ℕ} {C : BinaryCode (n+1)} (hk : rank C = k)
    (hd : HasMinDistanceAtLeast C d) (h : 2 ≤ d) (i : Fin (n+1)) :
    ∃ E : BinaryCode n, rank E = k ∧ HasMinDistanceAtLeast E (d-1) := by
  let f := (eraseSite i).comp C.subtype
  have loss (x : C) : wt (f x) + (x.val i).val = wt x.val := erase_weight i x.val
  have lower (x : C) (hx : x ≠ 0) : d - 1 ≤ wt (f x) := by
    have lo := hd _ x.property (fun hz => hx (Subtype.ext hz))
    have hb := (x.val i).val_lt
    change (x.val i).val < 2 at hb
    change d ≤ wt x.val at lo
    have hl := loss x
    omega
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra! hn
    have hl := lower x hn
    rw [hx] at hl
    simp [wt] at hl
    omega
  have hd' : HasMinDistanceAtLeast f.range (d-1) := by
    rintro y ⟨x, rfl⟩ hy
    exact lower x (fun hx => hy (hx ▸ map_zero f))
  have ha := effective_away (C := f.range) {i} (by
    rintro ⟨_, x, rfl⟩ j hj
    obtain rfl := Finset.mem_singleton.mp hj
    simp [f, eraseSite])
  simp only [Finset.card_singleton] at ha
  exact compressed ((LinearMap.finrank_range_of_inj inj).trans hk) hd' (by omega)

 
theorem parity_extension {n k d : ℕ} {C : BinaryCode n} (hk : rank C = k)
    (hd : HasMinDistanceAtLeast C d) :
    ∃ E : BinaryCode (n+1), rank E = k ∧
      HasMinDistanceAtLeast E (d + d%2) ∧ ∀ x : E, 2 ∣ wt x.val := by
  let f := (extendParity (n := n)).comp C.subtype
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (funext fun j => congrFun h j.succ)
  refine ⟨f.range, (LinearMap.finrank_range_of_inj inj).trans hk, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ hx
    have hw := hd _ x.property (fun h => hx ((show x=0 from Subtype.ext h) ▸ map_zero f))
    change d + d%2 ≤ hammingNorm (extendParity x.val)
    rw [extend_weight]
    omega
  · rintro ⟨_, x, rfl⟩
    change 2 ∣ hammingNorm (extendParity x.val)
    rw [extend_weight]
    omega

theorem first_on_weights {n : ℕ} {C : BinaryCode n} (hf : full C) (s : Finset ℕ)
    (hs : ∀ x : C, wt x.val ∈ s) :
    2 * (∑ i ∈ s, (i : ℤ) * wordCount C i) = (2 : ℤ)^(rank C) * n := by
  rw [← sum_on_weights C s hs (fun i => (i : ℤ))]
  exact first_moment hf

theorem second_on_weights {n : ℕ} {C : BinaryCode n} (hf : full C) (s : Finset ℕ)
    (hs : ∀ x : C, wt x.val ∈ s) :
    4 * (∑ i ∈ s, (i : ℤ)^2 * wordCount C i) =
      (2 : ℤ)^(rank C) * ((n : ℤ)^2 + n + 2 * bPairs C) := by
  rw [← sum_on_weights C s hs (fun i => (i : ℤ)^2)]
  exact second_moment hf

end BinaryD26
