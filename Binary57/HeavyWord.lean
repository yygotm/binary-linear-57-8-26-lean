import Binary57.BalancedEleven
import Binary57.EllipticChart
set_option maxRecDepth 4096
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

theorem heavy48_restrictions {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (c : C) (w : wt c.val=48) : c∉radical C ∧ delta C≤128 := by
  have nz : c≠0 := by rintro rfl; simp [wt] at w
  obtain ⟨j,hj⟩ := active_bit nz
  have p := (pair_moments hk hf hi ev c j hj).1
  dsimp only at p
  change hammingNorm c.val=48 at w
  have t : tval c.val=11 := by norm_num [tval,w]
  have odd : bitOdd c.val=1 := by norm_num [bitOdd,t]
  rw [t] at p
  have h := Finset.sum_le_sum (s:=(Binary58.half C j).erase 0) (fun x hx => by
    obtain ⟨ha,hb⟩ := pair_nonneg hd c x j hj hx
    have ob : 0 ≤ bitOdd (x+c).val := Int.emod_nonneg _ (by decide)
    exact mul_le_mul (show bitOdd x.val ≤ tval x.val by unfold bitOdd; omega)
      (show bitOdd (x+c).val ≤ tval (x+c).val by unfold bitOdd; omega) ob ha)
  have d := (candidate_range (candidates hk hd ev)).1
  have nr : c∉radical C := by
    intro hr
    have := rad_both ev c hr odd j hj; omega
  have e := nonrad_both hk ev c nr j hj
  rw [odd] at e
  exact ⟨nr,by omega⟩

theorem heavy46_nonradical {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val)
    (ub : delta C≠128) (c : C) (w : wt c.val=46) : c∉radical C := by
  intro hr
  have h := singular_radical_of_unbalanced hk ev ub hr
  change hammingNorm c.val=46 at w
  have one : halfBit c.val=1 := by unfold halfBit; rw [w]; decide
  exact zero_ne_one (h.symm.trans one)

theorem section_budget {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val)
    (hf : full C) (hi : Function.Injective (column C)) (c : C) (j : Fin 57) (hj : c.val j≠0)
    (h : wt c.val=48 ∨ wt c.val=46) :
    (∑ x ∈ (Binary58.half C j).erase 0,tval x.val*tval (x+c).val)=if wt c.val=48 then 31 else 50 := by
  have p := (pair_moments hk hf hi ev c j hj).1
  dsimp only at p
  change hammingNorm c.val=48 ∨ hammingNorm c.val=46 at h
  rcases h with h|h <;> norm_num [wt,tval,h] at p ⊢ <;> exact p

theorem outside_pair_sum {C : BinaryCode 57} (ev : ∀ x : C,2∣wt x.val) (c x : C) :
    tval x.val+tval (x+c).val = (wt (puncture c.val C x):ℤ)+((wt c.val:ℤ)-52)/2 := by
  have h := projected_pair c x
  change wt x.val+wt (x+c).val=wt c.val+2*wt (puncture c.val C x) at h
  have a := weight_t (ev x); have b := weight_t (ev (x+c))
  change (wt x.val:ℤ)=_ at a; change (wt (x+c).val:ℤ)=_ at b
  omega

def AfterBalanced (δ r : ℕ) : Prop :=
  (δ=96 ∧ r=4) ∨ (δ=112 ∧ r=2) ∨ (δ=120 ∧ r=0) ∨ (δ=136 ∧ r=0) ∨ (δ=144 ∧ r=2)

theorem afterBalanced (d26 : Binary58.NoCode 55 7 26) :
    (∃ C : BinaryCode 57,rank C=8 ∧ HasMinDistanceAtLeast C 26) ↔
    ∃ E : BinaryCode 57,rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧ (∀ x : E,2∣wt x.val) ∧
      full E ∧ Function.Injective (column E) ∧ AfterBalanced (delta E) (Module.finrank F (radical E)) ∧
      (∀ x : E,wt x.val≤48) ∧ 11≤Binary60.lines E Finset.univ := by
  constructor
  · intro existsCode
    obtain ⟨E,k,d,ev,hf,hi,cand⟩ := (stageOne d26).mp existsCode
    have nz := balanced_impossible k d ev hf hi
    refine ⟨E,k,d,ev,hf,hi,?_,weight_le_fortyeight k d hf hi ev,eleven_lines k d hf hi ev⟩
    unfold Candidate at cand; unfold AfterBalanced; omega
  · rintro ⟨C,k,d,_⟩; exact ⟨C,k,d⟩

end Binary57
