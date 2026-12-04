import Binary57.SelectedWalsh
import Binary57.PairParity
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem t_split {n} {x : Word n} (ev : 2∣wt x) :
    tval x=2*height x+bitOdd x := by
  have h := four_height ev
  have w := weight_t ev
  simp only [halfBit,ZMod.val_natCast] at h
  unfold bitOdd
  change (wt x:ℤ)=26+2*tval x at w
  change 4*height x=(wt x:ℤ)-28+2*(((wt x/2)%2:ℕ):ℤ) at h
  omega

theorem odd_sign {n} {C : BinaryCode n} (ev : ∀ x:C,2∣wt x.val) (x:C) :
    2*bitOdd x.val=1+chi x := by
  have w := weight_t (ev x)
  have ht := four_height (ev x)
  have ts := t_split (ev x)
  have f := (by decide : ∀ a:F,sign a=1-2*(a.val:ℤ)) (halfBit x.val)
  change chi x=_ at f
  linarith

theorem total_height {C : BinaryCode 57} (hk : rank C=8) (hf : full C)
    (hi : Function.Injective (column C)) (ev : ∀ x:C,2∣wt x.val) :
    2*∑ x:C,height x.val=320-(delta C:ℤ) := by
  have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => t_split (ev x))
  rw [(shifted_all hk hf hi ev).1,Finset.sum_add_distrib,←Finset.mul_sum,bitOdd_sum ev] at s; omega

noncomputable def products {n} {C : BinaryCode n} (c : C) (j : Fin n) : ℤ :=
  ∑ x∈(Binary58.half C j).erase 0,height x.val*height (x+c).val

theorem product_nonneg {C : BinaryCode 57} (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (c : C) (j : Fin 57) (hj : c.val j≠0) : 0≤products c j := by
  apply Finset.sum_nonneg; intro x hx
  obtain ⟨a,b⟩ := pair_nonneg hd c x j hj hx
  have pos (y:C) (h:0≤tval y.val) : 0≤height y.val := by
    have s := t_split (ev y); unfold bitOdd at s; omega
  exact mul_nonneg (pos x a) (pos (x+c) b)

private theorem cut_zero {n} {C : BinaryCode n} (j : Fin n) (f : C → ℤ) :
    (∑ x∈(Binary58.half C j).erase 0,f x)+f 0=∑ x∈Binary58.half C j,f x :=
  Finset.sum_erase_add _ _ (by simp [Binary58.half])

theorem product_identity {C : BinaryCode 57} (hk : rank C=8) (hf : full C)
    (hi : Function.Injective (column C)) (ev : ∀ x:C,2∣wt x.val) (ub : delta C≠128)
    (c : C) (nr : c∉radical C) (j : Fin 57) (hj : c.val j≠0) :
    32*products c j=8*(112-18*tval c.val-14*bitOdd c.val)-gamma C*(3-lambda c) := by
  let T (x:C) := height x.val
  let o (x:C) := bitOdd x.val
  let A := Binary58.half C j
  let S := A.erase 0
  let cross (x:C) := T x*o (x+c)+T (x+c)*o x
  have twist := height_transform hk ev ub c nr
  have all := total_height hk hf hi ev
  have avg := Finset.sum_congr (s₁:=Finset.univ) rfl (fun (x:C) _ =>
    show 2*(T x*o (x+c))=T x+T x*chi (x+c) by
      have h := odd_sign ev (x+c); change 2*o (x+c)=_ at h; linear_combination T x*h)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at avg
  have doubleAdd (x:C) : x+c+c=x := Subtype.ext (funext fun i => (by decide : ∀ a b:F,a+b+b=a) _ _)
  have split := split_sum c j hj (fun x => T x*o (x+c))
  simp only [doubleAdd] at split
  change (∑ x:C,T x*o (x+c))=∑ x∈A,cross x at split
  have cz : cross 0= -7*o c+T c := by
    change height (0:Word 57)*o (0+c)+T (0+c)*bitOdd (0:Word 57)=_
    rw [zero_add,show height (0:Word 57)= -7 by simp [height,halfBit],show bitOdd (0:Word 57)=1 by rw [bitOdd,tval_zero]; decide]; ring
  have cut := cut_zero j cross
  change (∑ x∈S,cross x)+cross 0=∑ x∈A,cross x at cut
  rw [cz] at cut
  have expansion (x:C) : tval x.val*tval (x+c).val=4*(T x*T (x+c))+2*cross x+o x*o (x+c) := by
    rw [t_split (ev x),t_split (ev (x+c))]; dsimp [T,cross,o]; ring
  have sum := Finset.sum_congr (s₁:=S) rfl (fun x _ => expansion x)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at sum
  have P := (pair_moments hk hf hi ev c j hj).1
  have O := nonrad_both hk ev c nr j hj
  change (∑ x∈S,tval x.val*tval (x+c).val)=_ at P
  change 2*(∑ x∈S,o x*o (x+c))=_ at O
  change (∑ x∈S,tval x.val*tval (x+c).val)=4*products c j+2*(∑ x∈S,cross x)+_ at sum
  rw [P] at sum
  have csplit := t_split (ev c)
  change tval c.val=2*T c+o c at csplit
  change 2*(∑ x:C,T x)=_ at all
  change 8*(∑ x:C,T x*chi (x+c))=_ at twist
  change 2*(∑ x:C,T x*o (x+c))=(∑ x:C,T x)+∑ x:C,T x*chi (x+c) at avg
  change 2*(∑ x∈S,o x*o (x+c))=(delta C:ℤ)-64-2*o c at O
  change 32*products c j=8*(112-18*tval c.val-14*o c)-gamma C*(3-lambda c)
  linarith

end Binary57.Marks
