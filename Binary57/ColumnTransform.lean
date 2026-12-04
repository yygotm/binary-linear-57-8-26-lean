import Binary57.PolarFourier
import Binary57.HeightLayers
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C:BinaryCode 57}

noncomputable def colMass (C:BinaryCode 57) (I:Finset (Fin 57)) (x:C) : ℤ :=
  ∑ i∈I,if rep C i=x then 1 else 0

theorem col_transform (I:Finset (Fin 57)) (x:C) :
    transform (colMass C I) x=∑ i∈I,K x (rep C i) := by
  simp only [transform,colMass,Finset.sum_mul]; rw [Finset.sum_comm]
  simp [ite_mul,eq_comm]

theorem col_total (I:Finset (Fin 57)) : ∑ x:C,colMass C I x=(I.card:ℤ) := by
  unfold colMass; rw [Finset.sum_comm]; simp [eq_comm]

theorem code_marked (hr:Module.finrank F (radical C)=0) (i:Fin 57) : marked C i := by
  have m:i∈selected C := by rw [all_marked hr]; exact Finset.mem_univ i
  exact (Finset.mem_filter.mp m).2

theorem sumK_bits (hr:Module.finrank F (radical C)=0) (I:Finset (Fin 57)) (x:C) :
    transform (colMass C I) x=(I.card:ℤ)-2*ones I x := by
  rw [col_transform]
  have v (i:Fin 57) : K x (rep C i)=1-2*((x.val i).val:ℤ) := by
    unfold K; rw [rep_at (code_marked hr i)]
    exact (by decide : ∀ a:F,sign a=1-2*(a.val:ℤ)) _
  simp only [v,ones,Nat.cast_sum,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem col_height (hr:Module.finrank F (radical C)=0) (ev:∀ x:C,2∣wt x.val) (x:C) :
    8*height x.val=3-transform (colMass C Finset.univ) x-2*chi x := by
  have h:=four_height (ev x)
  have v:=sumK_bits hr Finset.univ x
  rw [Finset.card_univ,Fintype.card_fin,show ones Finset.univ x=wt x.val from (norm_eq_sum _).symm] at v
  have b : chi x=1-2*((halfBit x.val).val:ℤ) := (by decide : ∀ a:F,sign a=1-2*(a.val:ℤ)) _
  change 4*height x.val=(wt x.val:ℤ)-28+2*((halfBit x.val).val:ℤ) at h
  norm_num1 at v; omega

theorem chi_product (ev:∀ x:C,2∣wt x.val) (u x:C) : chi (x+u)=chi x*chi u*K x u := by
  dsimp only [chi,K]; rw [halfBit_add ev,sign_add,sign_add]

theorem chi_transform (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (u:C) :
    transform chi u=gamma C*chi u := by
  have shift:=Equiv.sum_comp (Equiv.addRight u) chi
  change (∑ x:C,chi (x+u))=∑ x:C,chi x at shift
  rw [show (∑ x:C,chi x)=gamma C from code_sign hk ev] at shift
  have row (x:C) : chi x*K u x=chi (x+u)*chi u := by
    rw [chi_product ev,kernel_sym u x]
    have v : (chi u)^2=1 := (by decide : ∀ a:F,(sign a)^2=1) _
    linear_combination -(chi x*K x u)*v
  unfold transform; simp_rw [row]; rw [←Finset.sum_mul,shift]

theorem height_spectrum (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=0)
    (u:C) (nz:u≠0) : 8*transform (fun x:C=>height x.val) u=
      -256*colMass C Finset.univ u-2*gamma C*chi u := by
  have pt (x:C) : 8*(height x.val*K u x)=3*K u x-transform (colMass C Finset.univ) x*K u x-2*(chi x*K u x) := by
    linear_combination K u x*col_height hr ev x
  have sum:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>pt x)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at sum
  have z : (∑ x:C,K u x)=0 := by simp_rw [kernel_sym u]; rw [orthogonality hk hr,if_neg nz]
  change 8*transform (fun x:C=>height x.val) u=3*(∑ x:C,K u x)-transform (transform (colMass C Finset.univ)) u-2*transform chi u at sum
  rw [z,transform_twice hk hr,chi_transform hk ev] at sum
  linarith
end Binary57.Marks
