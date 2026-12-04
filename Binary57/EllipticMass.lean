import Binary57.ColumnTransform
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57}
noncomputable def N (x:C) : ℤ := if halfBit x.val=1 then height x.val else 0
noncomputable def L (x:C) : ℤ := N x+2*colMass C (nonsing C) x

theorem L_nonneg (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (x:C) : 0≤L x := by
  have p : 0≤colMass C (nonsing C) x := Finset.sum_nonneg (fun _ _ => by split <;> decide)
  have q : 0≤N x := by
    unfold N; split_ifs with e
    · apply Chart.height_nonneg_word hd ev; rintro rfl; simp [halfBit] at e
    · rfl
  unfold L; omega

theorem N_total (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (ell:delta C=120) (hr:Module.finrank F (radical C)=0) : ∑ x:C,N x=28+2*((nonsing C).card:ℤ) := by
  let J (x:C) : ℤ := if halfBit x.val=0 then height x.val else 0
  have cut:=Finset.sum_erase_add (Finset.univ:Finset C) J (Finset.mem_univ 0)
  change singularTotal C+J 0=∑ x:C,J x at cut
  have sum:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun (x:C) _ =>
    show height x.val=J x+N x by rcases Binary60.Low.bitCases (halfBit x.val) with z|z <;> simp [J,N,z])
  rw [Finset.sum_add_distrib] at sum
  have t:=total_height hk hf hi ev
  rw [ell] at t; rw [singular_120 hk ev hf hi ell hr,show J 0= -7 by norm_num [J,halfBit,height]] at cut
  omega

theorem L_total (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (ell:delta C=120) (hr:Module.finrank F (radical C)=0) : ∑ x:C,L x=28+4*((nonsing C).card:ℤ) := by
  simp only [L,Finset.sum_add_distrib,←Finset.mul_sum,col_total,N_total hk ev hf hi ell hr]; ring

theorem L_eigen (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (ell:delta C=120)
    (hr:Module.finrank F (radical C)=0) (c:C) (q:halfBit c.val=1) : transform L c= -8*L c := by
  have nz:c≠0 := by rintro rfl; simp [halfBit] at q
  have nr:c∉radical C := by rw [Submodule.finrank_eq_zero.mp hr]; exact nz
  have signC:chi c= -1 := by unfold chi; rw [q]; decide
  have gammaC:gamma C= -16 := by rw [gamma,ell]; decide
  have t:=height_spectrum hk ev hr c nz; rw [gammaC,signC] at t
  have cross:=height_transform hk ev (by omega) c nr; rw [gammaC] at cross
  have pt (x:C) : 2*(N x*K c x)=height x.val*K c x+height x.val*chi (x+c) := by
    rw [chi_product ev,signC,kernel_sym x c]
    rcases Binary60.Low.bitCases (halfBit x.val) with z|z <;> simp [N,chi,z,sign] <;> ring
  have row:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => pt x)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at row
  change 2*transform N c=transform (fun x:C=>height x.val) c+_ at row
  have tr : transform L c=transform N c+2*transform (colMass C (nonsing C)) c := by
    unfold transform; simp only [L,add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
  have count : colMass C (nonsing C) c=colMass C Finset.univ c := by
    unfold colMass nonsing; rw [Finset.sum_filter,all_marked hr]
    apply Finset.sum_congr rfl; intro i _
    by_cases eq:rep C i=c <;> simp [eq,q]
  have h:=four_height (ev c); rw [q,show (1:F).val=1 by decide] at h
  change 4*height c.val=(wt c.val:ℤ)-28+2*(1:ℤ) at h
  have lam:=lambda_counts c; rw [all_marked hr,Finset.card_univ,Fintype.card_fin,show ones Finset.univ c=wt c.val from (norm_eq_sum _).symm] at lam
  rw [sumK_bits hr] at tr; rw [L,N,if_pos q,count]; norm_num1 at lam; linarith
end Binary57.Marks
