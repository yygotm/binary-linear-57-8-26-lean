import Binary57.RootTwo
import Binary57.LinesBound
namespace Binary57.DoublePeak
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 6144
set_option maxHeartbeats 450000

theorem high_lines {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (hf : full C) (hi : Function.Injective (column C)) (ev : ∀ x : C,2∣wt x.val)
    (ell : delta C=96) (c : C) (hw : wt c.val=42 ∨ wt c.val=46) : 26≤Binary60.lines C Finset.univ := by
  have nz : c≠0 := by rintro rfl; simp [wt] at hw
  obtain ⟨j,hj⟩ := active_bit nz
  have lo := (local_inequality hk hd hf hi ev c j hj).1
  have prod := (pair_moments hk hf hi ev c j hj).1
  have nr : c∉radical C := by
    intro hr; have z := singular_radical_of_unbalanced hk ev (by omega) hr
    change hammingNorm c.val=42 ∨ hammingNorm c.val=46 at hw
    rcases hw with h|h <;> rw [halfBit,h] at z <;> contradiction
  have odd := nonrad_both hk ev c nr j hj
  have sum := (pair_lower hd ev (weight_le_fifty hk hd hf hi ev) c j hj).1
  dsimp only at prod lo sum
  rw [prod,lo] at sum
  have lpos := Binary60.lines_nonneg C (outside c.val)
  change hammingNorm c.val=42 ∨ hammingNorm c.val=46 at hw
  have t : tval c.val=8 ∨ tval c.val=10 := by rcases hw with h|h <;> simp [tval,h]
  rcases t with t|t <;> have o : bitOdd c.val=0 := by norm_num [bitOdd,t]
  all_goals rw [ell,o] at odd; rw [t] at sum; norm_num1 at odd sum; omega

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {d : V} (N : Y → Layer d)
def large := Finset.univ.filter (fun y => 2<(N y).Freq)
def activeLayers := Finset.univ.filter (fun y => (N y).l≠0)

theorem census (ne : d≠0) (ten : Fintype.card Y=10) (top : ∀ y x,(N y).T x≤5)
    (B w : ℤ) (cases : w=2 ∨ w=6 ∨ w=8 ∨ w=10)
    (mom2 : (∑ y,∑ x,((N y).T x)^2)=214+w)
    (mom3 : 2*((∑ y,∑ x,((N y).T x)^3)+3*B)=1292+ (9*w))
    (high : ∀ y x,4≤(N y).T x → 26≤B) :
    (large N).card≤2 ∧ (∑ y,(N y).Freq)+(activeLayers N).card≤24 := by
  classical
  let b := (large N).card
  have each (y : Y) := (N y).local_budget ne (top y)
  have h2 : b≤2 := by
    by_contra! bad
    have some : (large N).Nonempty := Finset.card_pos.mp (by change 0<b; omega)
    obtain ⟨y,hy⟩ := some
    have many := (each y).2.2 (Finset.mem_filter.mp hy).2
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<2) many)
    have minB := high y x (Finset.mem_filter.mp hx).2
    have row (j : Y) : 48*(if 2<(N j).Freq then (1:ℤ) else 0)≤
        (∑ x,((N j).T x)^3)-3*(∑ x,((N j).T x)^2)+20 := by
      let H := (N j).T
      have bit (x : V) : 24*(if 4≤H x then (1:ℤ) else 0)≤(H x)^3-3*(H x)^2+2*H x := by
        have a := (N j).nn x; have b := top j x
        change 0≤H x at a; change H x≤5 at b
        interval_cases e : H x <;> decide
      have e := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => bit x)
      rw [←Finset.mul_sum,←Finset.sum_filter,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum] at e
      change _≤_-_+2*(∑ x,(N j).T x) at e
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one,(N j).total] at e
      by_cases k : 2<(N j).Freq
      · have ct := (each j).2.2 k
        change 2≤(Finset.univ.filter (fun x => 4≤H x)).card at ct
        simp only [if_pos k,mul_one]; exact le_trans (by exact_mod_cast (show 48≤24*(Finset.univ.filter (fun x => 4≤H x)).card by omega)) e
      · simp only [if_neg k,mul_zero]; exact le_trans (by positivity) e
    have all := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => row y)
    rw [←Finset.mul_sum,←Finset.sum_filter,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at all
    simp only [Finset.sum_const,Finset.card_univ,ten,nsmul_eq_mul,mul_one] at all
    change 48*(b:ℤ)≤_ at all
    omega
  have row (y : Y) : (N y).Freq+(if (N y).l≠0 then 1 else 0)≤2+2*(if 2<(N y).Freq then 1 else 0) := by
    have upper := (each y).1
    by_cases h : (N y).l≠0
    · have le := (each y).2.1 h; simp only [if_pos h,if_neg (show ¬2<(N y).Freq by omega)]; omega
    · simp only [if_neg h,add_zero]; split_ifs <;> omega
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => row y)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,←Finset.sum_filter] at all
  simp only [Finset.sum_const,Finset.card_univ,ten,nsmul_eq_mul,mul_one] at all
  change (∑ y,(N y).Freq)+(activeLayers N).card≤10*2+2*b at all
  exact ⟨h2,by omega⟩
end Binary57.DoublePeak
