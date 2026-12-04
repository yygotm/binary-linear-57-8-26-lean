import Binary57.MarkedCounts
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192

theorem origin_transform {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val)
    (ub : delta C≠128) : 8*(∑ x:C,height x.val*chi x)=gamma C*(3-lambda (0:C))-512 := by
  have sums := Finset.sum_congr (s₁:=Finset.univ) rfl (fun (i : Fin 57) _ => shifted_column hk ev ub (0:C) i)
  rw [Finset.sum_comm] at sums
  rw [←Finset.sum_filter] at sums
  change _=∑ i∈selected C,gamma C*_ at sums
  rw [←Finset.mul_sum] at sums
  change (∑ x : C,∑ i : Fin 57,sign (x.val i)*chi (x+(0:C)))=gamma C*lambda (0:C) at sums
  have point (x : C) : 8*(height x.val*chi (x+(0:C)))=3*chi (x+(0:C))-
      (∑ i : Fin 57,sign (x.val i)*chi (x+(0:C)))-2*(chi x*chi (x+(0:C))) := by
    rw [←Finset.sum_mul]
    have sig := signed_univ (x:=x.val)
    have bit : 2*((halfBit x.val).val:ℤ)=1-chi x := (by decide : ∀ b:F,2*(b.val:ℤ)=1-sign b) _
    have h := four_height (ev x)
    change (∑ i : Fin 57,sign (x.val i))=57-2*(wt x.val:ℤ) at sig
    linear_combination 2*(chi (x+(0:C)))*h + 2*(chi (x+(0:C)))*bit + (chi (x+(0:C)))*sig
  have all := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => point x)
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib] at all
  have diagonal (x:C) : chi x*chi (x+(0:C))=1 := by rw [add_zero]; exact (by decide : ∀ a:F,sign a*sign a=1) _
  simp_rw [diagonal] at all
  simp only [add_zero,Finset.sum_const,Finset.card_univ,card8 hk,nsmul_eq_mul,mul_one] at all sums
  rw [show (∑ x:C,chi x)=gamma C from code_sign hk ev,sums] at all
  rw [all]; norm_num; ring

noncomputable def singularTotal {n} (C : BinaryCode n) : ℤ :=
  ∑ x∈Finset.univ.erase (0:C),if halfBit x.val=0 then height x.val else 0

theorem singular_sum {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val)
    (hf : full C) (hi : Function.Injective (column C)) (ub : delta C≠128) :
    16*singularTotal C=4*(320-(delta C:ℤ))+gamma C*(3-(selected C).card+2*(nonsing C).card)-400 := by
  let H (x:C) : ℤ := if halfBit x.val=0 then height x.val else 0
  have z : H 0= -7 := by norm_num [H,halfBit,height]
  have cut := Finset.sum_erase_add (Finset.univ : Finset C) H (Finset.mem_univ (0:C))
  change singularTotal C+H 0=∑ x:C,H x at cut
  have row (x:C) : 2*H x=height x.val+height x.val*chi x := by
    have b := Binary60.Low.bitCases (halfBit x.val)
    rcases b with a|a <;> simp [H,chi,a,sign] <;> ring
  have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => row x)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at s
  have g := origin_transform hk ev ub
  have l := lambda_counts (0:C)
  simp [ones] at l
  rw [l] at g
  have total := total_height hk hf hi ev
  rw [z] at cut
  linear_combination 8*s + g + 4*total + 16*cut

end Binary57.Marks
