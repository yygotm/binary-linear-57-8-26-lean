import Binary57.EllipticCorrelation
import Binary57.MassTwo
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57}
noncomputable def Z57 (x:C):ℤ:=colMass C Finset.univ x
noncomputable def H57 (x:C):ℤ:=height x.val-N x+7*atom 0 x

theorem Z57_bit (hr:Module.finrank F (radical C)=0) (hi:Function.Injective (column C)) (x:C) :
    Z57 x=0 ∨ Z57 x=1 := by
  have inj:Function.Injective (rep C):=fun i j e=>rep_inj hi (code_marked hr i) (code_marked hr j) e
  have h:=Finset.sum_image (f:=fun y:C=>if y=x then (1:ℤ) else 0) (s:=Finset.univ) (g:=rep C) (Set.injOn_of_injective inj)
  unfold Z57 colMass; rw [←h]
  by_cases b:x∈Finset.univ.image (rep C) <;> simp [b]

theorem Z57_nonsing (hr:Module.finrank F (radical C)=0) (empty:nonsing C=∅) {x:C} (q:halfBit x.val=1) : Z57 x=0:=by
  unfold Z57 colMass; apply Finset.sum_eq_zero; intro i _; apply if_neg; intro e
  have mem:i∈nonsing C:=Finset.mem_filter.mpr ⟨all_marked hr ▸ Finset.mem_univ _,e ▸ q⟩
  rw [empty] at mem; exact Finset.notMem_empty _ mem

theorem Z57_zero (hr:Module.finrank F (radical C)=0) (hf:full C) : Z57 (0:C)=0:=by
  unfold Z57 colMass; apply Finset.sum_eq_zero; intro i _; apply if_neg; intro e
  apply hf i; ext x; change x.val i=0
  rw [←rep_at (code_marked hr i) x,e]; simp [dot]

theorem H57_positive (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (x:C):0≤H57 x:=by
  by_cases z:x=0
  · subst x; norm_num [H57,N,height,halfBit,atom]
  have h:=Chart.height_nonneg_word hd ev x z
  simp only [H57,N,atom,if_neg z,mul_zero,add_zero]; split <;> omega

theorem H57_zero_spectrum (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (ell:delta C=120) (hr:Module.finrank F (radical C)=0) (empty:nonsing C=∅) :
    transform H57 (0:C)=79 := by
  have n:=N_total hk ev hf hi ell hr
  have t:=total_height hk hf hi ev; rw [ell] at t; rw [empty,Finset.card_empty] at n
  simp only [transform,H57,K,Submodule.coe_zero,dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
    show sign 0=1 by decide,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  have a:(∑ x:C,atom 0 x)=1:=by simp [atom]
  rw [a]; omega

theorem H57_spectrum (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (ell:delta C=120) (hr:Module.finrank F (radical C)=0) (empty:nonsing C=∅) (u:C) (nz:u≠0) :
    transform H57 u=7+chi u*(56-2*(wt u.val:ℤ))-16*Z57 u := by
  have t:=height_spectrum hk ev hr u nz; have n:=aux_mass hk ev hf hi ell hr empty u
  have b:=aux_weight_formula hk ev hf hi ell hr empty u nz
  have g:gamma C= -16:=by rw [gamma,ell]; decide
  rw [g] at t
  have id:transform H57 u=transform (fun x:C=>height x.val) u-transform N u+7:=by
    unfold transform H57
    simp only [add_mul,sub_mul,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
      atom,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp [K,dot,sign]
  rw [id]; rcases Binary60.Low.bitCases (halfBit u.val) with q|q
  · rw [if_pos q] at b; have h:chi u=1:=by simp [chi,q,sign]
    unfold Z57; rw [h] at t ⊢; linarith
  · rw [if_neg (by rw [q]; decide)] at b
    have h:chi u= -1:=by simp [chi,q,sign]
    have z:=Z57_nonsing hr empty q; change colMass C Finset.univ u=0 at z
    unfold Z57; rw [h] at t ⊢; linarith
end Binary57.Marks
