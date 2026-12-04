import Binary57.StageOne
import Binary60.Local

namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open Binary60 (lines shift_power third_by_lines_on dup_zero)
open scoped BigOperators Classical

def tval {n : ℕ} (x : Word n) : ℤ := ((hammingNorm x : ℤ)-26)/2

theorem tval_zero (n : ℕ) : tval (0 : Word n) = -13 := by norm_num [tval]

theorem weight_t {n : ℕ} {x : Word n} (h : 2 ∣ hammingNorm x) :
    (hammingNorm x : ℤ) = 26 + 2*tval x := by unfold tval; omega

theorem card8 {n} {C : BinaryCode n} (hk : rank C=8) : Fintype.card C = 256 := by
  rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=8 from hk]; decide

 

theorem raw_moments {n : ℕ} (C : BinaryCode n) (hf : full C) (hi : Function.Injective (column C)) :
    let W := fun x : C => (hammingNorm x.val : ℤ)
    let N := (2:ℤ)^rank C
    2*∑ x,W x = N*n ∧ 4*∑ x,(W x)^2 = N*n*(n+1) ∧
    8*∑ x,(W x)^3 = N*(n^2*(n+3)-6*lines C Finset.univ) := by
  let W := fun x : C => (hammingNorm x.val : ℤ)
  obtain ⟨p,q,r⟩ := shift_power (α:=C) Finset.univ (fun x => signed Finset.univ x.val)
    W n 2 (fun _ => signed_univ _)
  rw [signed_first hf] at p
  rw [signed_second,dup_zero hi] at q
  rw [third_by_lines_on hf] at r
  have card : Fintype.card C = 2^rank C := by rw [Module.card_eq_pow_finrank (K:=F)]; rfl
  simp only [Finset.card_univ,Fintype.card_fin,card,Nat.cast_pow,Nat.cast_ofNat,
    zero_mul,mul_zero,add_zero] at p q r
  change 2*∑ x,W x = _ ∧ 4*∑ x,(W x)^2 = _ ∧ 8*∑ x,(W x)^3 = _
  change 0 = ↑n*(2:ℤ)^rank C-2*∑ x,W x at p
  constructor
  · linarith
  constructor
  · linear_combination (norm := ring_nf) -q + 2*(n:ℤ)*p
  · linear_combination (norm := ring_nf) r - 3*(n:ℤ)*q + 3*(n:ℤ)^2*p

theorem shifted_all {C : BinaryCode 57} (hk : rank C=8) (hf : full C)
    (hi : Function.Injective (column C)) (ev : ∀ x : C, 2 ∣ hammingNorm x.val) :
    (∑ x : C,tval x.val)=320 ∧ (∑ x : C,(tval x.val)^2)=1312 ∧
    (∑ x : C,(tval x.val)^3)=3920-24*lines C Finset.univ := by
  have hc := card8 hk
  obtain ⟨p,q,r⟩ := shift_power (α:=C) Finset.univ (fun x => signed Finset.univ x.val)
    (fun x => tval x.val) 5 4 (fun x => by rw [signed_univ,weight_t (ev x)]; norm_num; ring)
  rw [signed_first hf] at p
  rw [signed_second,dup_zero hi,hk] at q
  rw [third_by_lines_on hf,hk] at r
  simp only [Finset.card_univ,Fintype.card_fin,hc] at p q r
  norm_num1 at p q r
  omega

theorem shifted_nonzero {C : BinaryCode 57} (hk : rank C=8) (hf : full C)
    (hi : Function.Injective (column C)) (ev : ∀ x : C, 2 ∣ hammingNorm x.val) :
    let S := (Finset.univ : Finset C).erase 0
    (∑ x ∈ S,tval x.val)=333 ∧ (∑ x ∈ S,(tval x.val)^2)=1143 ∧
    (∑ x ∈ S,(tval x.val)^3)=6117-24*lines C Finset.univ := by
  obtain ⟨p,q,r⟩ := shifted_all hk hf hi ev
  have cut (f : C → ℤ) := Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ (0:C))
  have a := cut (fun x => tval x.val)
  have b := cut (fun x => (tval x.val)^2)
  have c := cut (fun x => (tval x.val)^3)
  simp only [Submodule.coe_zero,tval_zero] at a b c
  dsimp only
  norm_num1 at a b c
  omega

end Binary57
