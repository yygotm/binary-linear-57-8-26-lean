import Binary57.Pair57

set_option maxRecDepth 4096
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open Binary60 (lines)
open scoped BigOperators Classical

theorem active_bit {n} {C : BinaryCode n} {c : C} (hc : c ≠ 0) : ∃ j, c.val j ≠ 0 := by
  by_contra! h
  exact hc (Subtype.ext (funext h))

def bitOdd {n : ℕ} (x : Word n) : ℤ := tval x % 2

theorem bitOdd_sum {n} {C : BinaryCode n} (ev : ∀ x : C, 2 ∣ hammingNorm x.val) :
    ∑ x : C, bitOdd x.val = (delta C : ℤ) := by
  unfold delta
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  have := weight_t (ev x)
  unfold bitOdd
  split_ifs <;> omega

theorem pair_nonneg {C : BinaryCode 57} (hd : HasMinDistanceAtLeast C 26) (c x : C)
    (j : Fin 57) (hj : c.val j ≠ 0) (hx : x ∈ (Binary58.half C j).erase 0) :
    0 ≤ tval x.val ∧ 0 ≤ tval (x+c).val := by
  obtain ⟨hn,h⟩ := Finset.mem_erase.mp hx
  have xj : x.val j=0 := (Finset.mem_filter.mp h).2
  have ha := hd x.val x.property (fun e => hn (Subtype.ext e))
  have hb := hd (x+c).val (x+c).property (by
    intro he
    have := congrFun he j
    change x.val j + c.val j = 0 at this
    simpa [xj,hj] using this)
  unfold tval
  omega

theorem local_inequality {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (hf : full C) (hi : Function.Injective (column C)) (ev : ∀ x : C, 2 ∣ hammingNorm x.val)
    (c : C) (j : Fin 57) (hj : c.val j ≠ 0) :
    let t := fun x : C => tval x.val
    let S := (Binary58.half C j).erase 0
    (∑ x ∈ S, t x*t (x+c)*(t x+t (x+c)-2)) =
        13*(t c)^2-291*t c+1360+8*lines C Finset.univ-32*lines C (outside c.val) ∧
    0 ≤ ∑ x ∈ S, t x*t (x+c)*(t x+t (x+c)-2) := by
  dsimp only
  obtain ⟨p,q⟩ := pair_moments hk hf hi ev c j hj
  constructor
  · simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    linarith only [p,q]
  · apply Finset.sum_nonneg
    intro x hx
    obtain ⟨a,b⟩ := pair_nonneg hd c x j hj hx
    rcases eq_or_lt_of_le a with h|h
    · simp [← h]
    rcases eq_or_lt_of_le b with g|g
    · rw [← g]; simp
    exact mul_nonneg (mul_nonneg a b) (by omega)

theorem weight_le_fifty {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (hf : full C) (hi : Function.Injective (column C)) (ev : ∀ x : C, 2 ∣ hammingNorm x.val)
    (c : C) : hammingNorm c.val ≤ 50 := by
  by_cases hz : c=0
  · simp [hz]
  obtain ⟨j,hj⟩ := active_bit hz
  have p := (pair_moments hk hf hi ev c j hj).1
  have h := Finset.sum_nonneg (fun x hx =>
    mul_nonneg (pair_nonneg hd c x j hj hx).1 (pair_nonneg hd c x j hj hx).2)
  rw [p] at h
  change 0 ≤ 240-19*tval c.val at h
  have := weight_t (ev c)
  omega

theorem even_residual_of_radical {n} {C : BinaryCode n} (ev : ∀ x : C, 2 ∣ hammingNorm x.val)
    {c : C} (hr : c ∈ radical C) (x : C) : 2 ∣ hammingNorm (puncture c.val C x) := by
  have split : hammingNorm (puncture c.val C x) + overlap x.val c.val = hammingNorm x.val := by
    simp only [norm_eq_sum, overlap, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have tab : ∀ a b : F, (if b = 0 then a else 0).val + (a*b).val = a.val := by decide
    exact tab _ _
  have he : 2 ∣ overlap x.val c.val := (ZMod.natCast_eq_zero_iff ..).mp ((overlap_mod ..).trans (hr x))
  have := ev x
  omega

theorem weight_fifty_not_radical {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C, 2 ∣ hammingNorm x.val) {c : C} (hw : hammingNorm c.val=50) :
    c ∉ radical C := by
  intro hr
  have hc : c ≠ 0 := by rintro rfl; simp at hw
  have hdim := residual_dimension hd c hc (by omega)
  change Module.finrank F C = 8 at hk
  have hd2 : HasMinDistanceAtLeast (puncture c.val C).range 2 := by
    rintro y ⟨x,rfl⟩ hn
    have he := even_residual_of_radical ev hr x
    have hp := Nat.pos_of_ne_zero (fun z => hn (hammingNorm_eq_zero.mp z))
    omega
  have hg := griesmer _ 2 hd2
  rw [show Module.finrank F (puncture c.val C).range = 7 by omega] at hg
  have := effective_residual c
  have := effective_le C
  norm_num [g] at hg
  omega

end Binary57
