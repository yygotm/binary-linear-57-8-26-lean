import Binary57.EllipticDegree
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
variable {C:BinaryCode 57}
noncomputable def auxWeight (u:C) := ∑ x:C,if dot x.val u.val=1 then N x else 0

theorem aux_mass (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (ell:delta C=120) (hr:Module.finrank F (radical C)=0) (empty:nonsing C=∅) (u:C) :
    2*auxWeight u=28-transform N u := by
  have row (x:C) : 2*(if dot x.val u.val=1 then N x else 0)=N x-N x*K u x := by
    rw [kernel_sym u x]; rcases Binary60.Low.bitCases (dot x.val u.val) with h|h <;> simp [K,sign,h] <;> ring
  have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>row x)
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,N_total hk ev hf hi ell hr,empty] at h
  simpa only [auxWeight,transform,Finset.card_empty,Nat.cast_zero,mul_zero,add_zero] using h

 
theorem aux_weight_formula (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (ell:delta C=120) (hr:Module.finrank F (radical C)=0) (empty:nonsing C=∅) (u:C) (nz:u≠0) :
    auxWeight u=if halfBit u.val=0 then 40-(wt u.val:ℤ)+8*colMass C Finset.univ u else (wt u.val:ℤ)-12 := by
  have h:=aux_mass hk ev hf hi ell hr empty u
  have n:u∉radical C:=by rw [Submodule.finrank_eq_zero.mp hr]; exact nz
  have g:gamma C= -16 := by rw [gamma,ell]; decide
  have t:=height_spectrum hk ev hr u nz
  have c:=height_transform hk ev (by omega) u n
  rw [g] at t c
  have lam:=lambda_counts u
  rw [empty,all_marked hr,Finset.card_univ,Fintype.card_fin,show ones Finset.univ u=wt u.val from (norm_eq_sum _).symm] at lam
  simp only [Finset.card_empty,ones,Finset.sum_empty,Nat.cast_zero,mul_zero,sub_zero,add_zero] at lam
  have pt (x:C) : 2*(N x*K u x)=height x.val*K u x-chi u*(height x.val*chi (x+u)) := by
    rw [chi_product ev,kernel_sym x u]
    rcases Binary60.Low.bitCases (halfBit x.val) with a|a <;> rcases Binary60.Low.bitCases (halfBit u.val) with b|b <;> simp [N,chi,a,b,sign] <;> ring
  have s:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>pt x)
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib] at s
  change 2*transform N u=transform (fun x:C=>height x.val) u-chi u*(∑ x:C,height x.val*chi (x+u)) at s
  rcases Binary60.Low.bitCases (halfBit u.val) with z|z
  · have ch:chi u=1:=by unfold chi; rw [z]; decide
    rw [ch] at s t; simp [z]; norm_num1 at s t lam; linarith
  · have ch:chi u= -1:=by unfold chi; rw [z]; decide
    have off:colMass C Finset.univ u=0 := by
      apply Finset.sum_eq_zero; intro i _
      apply if_neg; intro eq
      have m:i∈nonsing C:=Finset.mem_filter.mpr ⟨by rw [all_marked hr]; exact Finset.mem_univ _,eq ▸ z⟩
      rw [empty] at m; exact Finset.notMem_empty _ m
    rw [ch] at s t; rw [off] at t; simp [z]; norm_num1 at s t lam; linarith

theorem small_doubles (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (empty:nonsing C=∅) : (∀ x:C,N x≤2) ∧ (∀ x y:C,N x=2 → N y=2 → dot x.val y.val=0) := by
  have same (x:C) : L x=N x:=by simp [L,colMass,empty]
  have q {x:C} (nz:N x≠0) : halfBit x.val=1:=by by_contra h; exact nz (by simp [N,h])
  constructor
  · intro x; by_contra! bad
    have cap:=perp_formula hk ev hf hi ell hr x (q (by omega))
    have pos (u:C) : 0≤(if dot u.val x.val=0 then L u else 0) := by split <;> first | exact L_nonneg hd ev u | rfl
    have lower:=Finset.single_le_sum (fun u (_ : u∈(Finset.univ:Finset C))=>pos u) (Finset.mem_univ x)
    change (if dot x.val x.val=0 then L x else 0)≤perpMass L x at lower
    rw [if_pos (Symplectic.alternating ev x),same] at lower
    rw [same,empty,Finset.card_empty] at cap; omega
  · intro x y a b; apply (Binary60.Low.bitCases _).resolve_right; intro one
    have h:=cross_formula hk ev hf hi ell hr x y (q (by omega)) (q (by omega)) one
    have p:=cross_nonneg hd ev x y; have s:=L_nonneg hd ev (x+y)
    rw [same x,same y,a,b,empty,Finset.card_empty] at h; omega
end Binary57.Marks
