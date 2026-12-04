import Binary57.LocalBounds
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Distance14 (compressed residual_exists ball_bound no13)
open scoped BigOperators Classical

theorem min_at_griesmer {n k d} {C : BinaryCode n} (hk : rank C=k)
    (hd : HasMinDistanceAtLeast C d) (tight : n < g k (d+1)) : ∃ x : C, wt x.val=d := by
  by_contra! no
  have h : HasMinDistanceAtLeast C (d+1) := by
    intro x hx hn
    have lo := hd x hx hn
    have ne := no ⟨x,hx⟩
    change hammingNorm x≠d at ne
    omega
  have e := (griesmer C _ h).trans (effective_le C)
  change g (rank C) (d+1) ≤ n at e
  rw [hk] at e
  omega

theorem no23_7_10 : NoCode 23 7 10 := by
  rintro ⟨C,hk,hd⟩
  obtain ⟨x,hx⟩ := min_at_griesmer hk hd (by decide)
  exact no13 (residual_exists (k:=6) hk hd x hx (by decide) (by decide))

theorem no9_6_3 : NoCode 9 6 3 := by
  rintro ⟨C,hk,hd⟩
  change rank C=6 at hk
  have h := ball_bound C hd
  rw [hk] at h; norm_num at h

theorem no15_7_6 : NoCode 15 7 6 := by
  rintro ⟨C,hk,hd⟩
  obtain ⟨x,hx⟩ := min_at_griesmer hk hd (by decide)
  exact no9_6_3 (residual_exists (k:=6) hk hd x hx (by decide) (by decide))

theorem no11_7_4 : NoCode 11 7 4 := by
  rintro ⟨C,hk,hd⟩
  let f := (eraseSite (0:Fin 11)).comp C.subtype
  have low (x : C) (hx : x ≠ 0) : 3 ≤ wt (f x) := by
    have := hd _ x.property (fun e => hx (Subtype.ext e))
    have he := erase_weight (0:Fin 11) x.val
    have hb : (x.val 0).val < 2 := (x.val 0).val_lt
    change 3 ≤ hammingNorm (eraseSite 0 x.val)
    omega
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    have lo := low x hn
    rw [hx] at lo; norm_num [wt] at lo
  have dist : HasMinDistanceAtLeast f.range 3 := by
    rintro _ ⟨x,rfl⟩ hn
    exact low x (fun e => hn (e ▸ map_zero f))
  have off := effective_away (C:=f.range) {(0:Fin 11)} (by
    rintro ⟨_,x,rfl⟩ i hi
    obtain rfl := Finset.mem_singleton.mp hi
    simp [f,eraseSite])
  simp only [Finset.card_singleton] at off
  obtain ⟨E,he,ed⟩ := compressed (N:=10) ((LinearMap.finrank_range_of_inj inj).trans hk) dist (by omega)
  have b := ball_bound E ed
  rw [he] at b; norm_num at b

theorem even_residual_exists {k d n w D : ℕ} {C : BinaryCode n} (hk : rank C=k+1)
    (hd : HasMinDistanceAtLeast C d) (ev : ∀ x : C, 2 ∣ hammingNorm x.val)
    (c : C) (hr : c ∈ radical C) (hw : hammingNorm c.val=w) (hp : 0<w) (hl : w<2*d)
    (round : ∀ b : ℕ, d-w/2 ≤ b → 2 ∣ b → D ≤ b) :
    ∃ E : BinaryCode (n-w), rank E=k ∧ HasMinDistanceAtLeast E D := by
  have hn : c≠0 := by rintro rfl; simp at hw; omega
  have rk := residual_dimension hd c hn (by omega)
  have dist := residual_distance hd c
  rw [hw] at dist
  have strong : HasMinDistanceAtLeast (puncture c.val C).range D := by
    rintro y ⟨x,rfl⟩ hn
    exact round _ (dist _ ⟨x,rfl⟩ hn) (even_residual_of_radical ev hr x)
  have he := effective_residual c
  have le := effective_le C
  apply compressed (C:=(puncture c.val C).range) (by unfold rank at *; omega) strong (by omega)

theorem nonsingular_root_weights {C : BinaryCode 57} (hk : rank C=8)
    (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C, 2 ∣ hammingNorm x.val)
    {c : C} (hr : c ∈ radical C) (hq : hammingNorm c.val%4=2)
    (hi : hammingNorm c.val≤48) : hammingNorm c.val=30 ∨ hammingNorm c.val=38 := by
  have hn : c.val≠0 := by rintro h; simp [h] at hq
  have lo := hd _ c.property hn
  have opts : hammingNorm c.val=26 ∨ hammingNorm c.val=30 ∨ hammingNorm c.val=34 ∨
      hammingNorm c.val=38 ∨ hammingNorm c.val=42 ∨ hammingNorm c.val=46 := by omega
  rcases opts with h|h|h|h|h|h
  · exact (Binary60.d14_proved (even_residual_exists (k:=7) hk hd ev c hr h (by decide)
      (by decide) (by intro b lb parity; omega))).elim
  · exact Or.inl h
  · exact (no23_7_10 (even_residual_exists (k:=7) hk hd ev c hr h (by decide)
      (by decide) (by intro b lb parity; omega))).elim
  · exact Or.inr h
  · exact (no15_7_6 (even_residual_exists (k:=7) hk hd ev c hr h (by decide)
      (by decide) (by intro b lb parity; omega))).elim
  · exact (no11_7_4 (even_residual_exists (k:=7) hk hd ev c hr h (by decide)
      (by decide) (by intro b lb parity; omega))).elim

end Binary57
