import Binary57.LocalBounds

set_option maxRecDepth 4096
set_option maxHeartbeats 250000
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open Binary60 (lines)
open scoped BigOperators Classical

theorem pair_product_sign {C : BinaryCode 57} (ev : ∀ x : C, 2 ∣ hammingNorm x.val) (x c : C) :
    (1-2*bitOdd x.val)*(1-2*bitOdd (x+c).val) =
      (2*bitOdd c.val-1)*sign (dot x.val c.val) := by
  have h := weight_add x.val c.val
  change hammingNorm (x+c).val + 2*overlap x.val c.val =
    hammingNorm x.val + hammingNorm c.val at h
  have ha := weight_t (ev x)
  have hb := weight_t (ev c)
  have hab := weight_t (ev (x+c))
  have hz : dot x.val c.val=0 ↔ 2 ∣ overlap x.val c.val := by
    change (∑ i,x.val i*c.val i)=0 ↔ _
    rw [← overlap_mod,ZMod.natCast_eq_zero_iff]
  unfold bitOdd sign
  simp only [hz]
  have bit (a : ℤ) : a%2=0 ∨ a%2=1 := by omega
  rcases bit (tval x.val) with h1|h1 <;> rcases bit (tval c.val) with h2|h2 <;>
    rcases bit (tval (x+c).val) with h3|h3 <;> split_ifs <;> rw [h1,h2,h3] <;> first | decide | omega

private theorem twice (x c : Word 57) : x+c+c=x := by
  funext i
  exact (by decide : ∀ a b : F,a+b+b=a) _ _

private theorem erase_half {n : ℕ} {C : BinaryCode n} (j : Fin n) (f : C → ℤ) :
    (∑ x ∈ (Binary58.half C j).erase 0, f x) + f 0 = ∑ x ∈ Binary58.half C j, f x :=
  Finset.sum_erase_add _ _ (by simp [Binary58.half])

theorem nonrad_both {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x : C, 2 ∣ hammingNorm x.val)
    (c : C) (hr : c ∉ radical C) (j : Fin 57) (hj : c.val j ≠ 0) :
    2*(∑ x ∈ (Binary58.half C j).erase 0, bitOdd x.val*bitOdd (x+c).val) =
      (delta C : ℤ)-64-2*bitOdd c.val := by
  let o := fun x : C => bitOdd x.val
  let A := Binary58.half C j
  let f := fun x : C => (1-2*o x)*(1-2*o (x+c))
  let l := (dotHom c.val).comp C.subtype.toAddMonoidHom
  have hn : l ≠ 0 := by
    intro e
    apply hr
    intro x
    exact DFunLike.congr_fun e x
  have ch := char_sum l
  rw [if_neg hn] at ch
  have z : (∑ x : C,f x)=0 := by
    have sumEq := Finset.sum_congr (s₁ := (Finset.univ : Finset C)) rfl (fun x _ => pair_product_sign ev x c)
    change (∑ x : C,f x) = _ at sumEq
    rw [sumEq]
    rw [← Finset.mul_sum]
    change (2*bitOdd c.val-1)*(∑ x : C,sign (l x))=0
    rw [ch,mul_zero]
  have sym (x : C) : f (x+c)=f x := by
    have e : x+c+c=x := Subtype.ext (twice _ _)
    dsimp only [f]; rw [e,mul_comm]
  rw [split_sum c j hj] at z
  simp only [sym,Finset.sum_add_distrib] at z
  have zhalf : (∑ x ∈ A,f x)=0 := by dsimp [A]; omega
  have hcard := split_sum c j hj (fun _ => (1:ℤ))
  have card := card8 hk
  simp only [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at hcard
  have hδ := split_sum c j hj o
  have os := bitOdd_sum ev
  change (∑ x : C,o x)=_ at os
  rw [os] at hδ
  have expand (x : C) : f x=1-2*(o x+o (x+c))+4*(o x*o (x+c)) := by dsimp only [f]; ring
  have exsum := Finset.sum_congr (s₁:=A) rfl (fun x _ => expand x)
  rw [exsum] at zhalf
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at zhalf
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at zhalf
  have cut := erase_half j (fun x : C => o x*o (x+c))
  change (∑ x ∈ A.erase 0,o x*o (x+c))+o 0*o (0+c)=∑ x ∈ A,o x*o (x+c) at cut
  have o0 : o 0=1 := by norm_num [o,bitOdd,tval_zero]
  simp only [o0,zero_add,one_mul] at cut
  change (delta C : ℤ)=∑ x ∈ A, (o x+o (x+c)) at hδ
  change (256:ℤ)*1=(A.card:ℤ)*(1+1) at hcard
  change 2*∑ x ∈ A.erase 0,o x*o (x+c) = (delta C:ℤ)-64-2*o c
  omega

theorem rad_matching {C : BinaryCode 57} (ev : ∀ x : C, 2 ∣ hammingNorm x.val)
    (c : C) (hr : c ∈ radical C) (ho : bitOdd c.val=1) (x : C) :
    bitOdd x.val = bitOdd (x+c).val := by
  have h := pair_product_sign ev x c
  rw [hr x,ho] at h
  change (1-2*bitOdd x.val)*(1-2*bitOdd (x+c).val) = (2*1-1)*(1:ℤ) at h
  unfold bitOdd at *
  have bit (a : ℤ) : a%2=0 ∨ a%2=1 := by omega
  rcases bit (tval x.val) with e|e <;> rcases bit (tval (x+c).val) with g|g <;> rw [e,g] at h ⊢ <;> norm_num at *

theorem rad_both {C : BinaryCode 57} (ev : ∀ x : C, 2 ∣ hammingNorm x.val)
    (c : C) (hr : c ∈ radical C) (ho : bitOdd c.val=1) (j : Fin 57) (hj : c.val j≠0) :
    2*(∑ x ∈ (Binary58.half C j).erase 0, bitOdd x.val*bitOdd (x+c).val) = (delta C:ℤ)-2 := by
  let o := fun x : C => bitOdd x.val
  have sym (x : C) : o (x+c)=o x := (rad_matching ev c hr ho x).symm
  have idp (x : C) : o x*o x=o x := by
    have : o x=0 ∨ o x=1 := by dsimp [o,bitOdd]; omega
    rcases this with h|h <;> simp [h]
  have h := split_sum c j hj o
  have os := bitOdd_sum ev
  change (∑ x : C,o x)=_ at os
  rw [os] at h
  simp only [sym,Finset.sum_add_distrib] at h
  change 2*(∑ x ∈ (Binary58.half C j).erase 0,o x*o (x+c)) = _
  simp_rw [sym,idp]
  have cut := Finset.sum_erase_add o (s:=Binary58.half C j)
    (show (0:C) ∈ Binary58.half C j by simp [Binary58.half])
  have o0 : o 0=1 := by norm_num [o,bitOdd,tval_zero]
  omega

end Binary57
