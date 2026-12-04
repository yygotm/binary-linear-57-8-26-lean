import Binary57.EllipticIndicators
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 720000
variable {C:BinaryCode 57}

theorem auxiliary_moments (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44) :
    (∑ x:C,auxWeight x)=128*28 ∧ (∑ x:C,(auxWeight x)^2)=64*(28*29+2*A57 C 4) := by
  have zn:N (0:C)=0:=by simp [N,halfBit]
  have z:=transform_twice hk hr N (0:C)
  change (∑ x:C,transform N x*K 0 x)=256*N 0 at z
  have k0 (x:C):K 0 x=1:=by simp [K,dot,sign]
  simp only [k0,mul_one,zn,mul_zero] at z
  have freq:=bucket_congr hd ev top (fun i=>nScalar i^2) (fun x:C=>(N x)^2)
    (fun x nz=>congrArg (·^2) (N_at_index hd ev top x nz))
  have cut:=Finset.sum_erase_add (Finset.univ:Finset C) (fun x:C=>(N x)^2) (Finset.mem_univ 0)
  rw [freq,zn] at cut
  obtain ⟨_,_,_,n2,_,_,n6,n8⟩:=distribution13 hk hd ev hf hi ell hr empty top
  norm_num [Finset.sum_range_succ,nScalar,n2,n6,n8] at cut
  have size:=card8 hk
  have row (x:C):=aux_mass hk ev hf hi ell hr empty x
  have rs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>row x)
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,z,Finset.sum_const,Finset.card_univ,size] at rs
  have sq (x:C):4*(auxWeight x)^2=784-56*transform N x+(transform N x)^2:=by nlinarith [congrArg (·^2) (row x)]
  have cs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>sq x)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,z,transform_norm hk hr,
    Finset.sum_const,Finset.card_univ,size,nsmul_eq_mul] at cs
  norm_num [nsmul_eq_mul] at rs cs
  constructor <;> omega
end Binary57.Marks
