import Binary57.EllipticAuxMoments
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57}
noncomputable def flags57 (C:BinaryCode 57) (i:ℕ):ℤ:=∑ x∈bucket C i,Z57 x

theorem joint_sum (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0) (top:∀ x:C,wt x.val≤44)
    (g:ℕ→ℤ→ℤ) :
    (∑ x∈Finset.univ.erase (0:C),g (wtIndex x) (Z57 x))=
    ∑ i∈Finset.range 10,(A57 C i*g i 0+flags57 C i*(g i 1-g i 0)) := by
  have cov:∀ x∈Finset.univ.erase (0:C),wtIndex x∈Finset.range 10:=fun x hx=>
    Finset.mem_range.mpr (index_meaning hd ev top x (Finset.mem_erase.mp hx).1).1
  have byF:=Finset.sum_fiberwise_of_maps_to cov (fun x=>g (wtIndex x) (Z57 x))
  rw [←byF]; apply Finset.sum_congr rfl; intro i _
  change (∑ x∈bucket C i,g (wtIndex x) (Z57 x))=_
  have row (x:C) (mx:x∈bucket C i):g (wtIndex x) (Z57 x)=g i 0+Z57 x*(g i 1-g i 0):=by
    rw [(Finset.mem_filter.mp mx).2]; rcases Z57_bit hr hi x with v|v <;> rw [v] <;> ring
  rw [Finset.sum_congr rfl row,Finset.sum_add_distrib,←Finset.sum_mul]
  simp [flags57,A57]

theorem q_at_index (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (top:∀ x:C,wt x.val≤44)
    (x:C) (nz:x≠0) : halfBit x.val=if wtIndex x%2=0 then 1 else 0 := by
  have w:=(index_meaning hd ev top x nz).2.2; change hammingNorm x.val=26+2*wtIndex x at w
  apply ZMod.val_injective; unfold halfBit; rw [w,ZMod.val_natCast]; split_ifs <;> simp only [ZMod.val_zero,ZMod.val_one] <;> omega

theorem aux_zero_injective (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (empty:nonsing C=∅) (u:C) (w:auxWeight u=0) : u=0 := by
  have pos (x:C):0≤N x:=by
    have p:=L_nonneg hd ev x; simpa [L,colMass,empty] using p
  have non (x:C):0≤N x*obs x u:=mul_nonneg (pos x) (Int.natCast_nonneg _)
  have all:=Finset.sum_eq_zero_iff_of_nonneg (s:=(Finset.univ:Finset C)) (fun x _=>non x)
  have z:=all.mp ((obs_weight u).trans w)
  have rad:u∈radical C:=by
    intro v; rw [dot_comm]
    have g:=aux_gram hk ev hf hi ell hr empty u v
    have b:(∑ x:C,N x*obs x u*obs x v)=0:=Finset.sum_eq_zero (fun x _=>by rw [z x (Finset.mem_univ _),zero_mul])
    rw [b,Int.cast_zero] at g; exact g.symm
  simpa only [Submodule.finrank_eq_zero.mp hr,Submodule.mem_bot] using rad

theorem flag_shape (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44) :
    (∀ i,i%2=0 → flags57 C i=0) ∧ (∀ i,i=7 ∨ i=9 → flags57 C i=A57 C i) ∧
    (∀ i,0≤flags57 C i ∧ flags57 C i≤A57 C i) := by
  have each {i:ℕ} {x:C} (mx:x∈bucket C i):x≠0 ∧ wtIndex x=i:=
    ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp mx).1).1,(Finset.mem_filter.mp mx).2⟩
  constructor
  · intro i p; exact Finset.sum_eq_zero (fun x mx=>Z57_nonsing hr empty (by rw [q_at_index hd ev top x (each mx).1,(each mx).2,if_pos p]))
  constructor
  · intro i it; have row (x:C) (mx:x∈bucket C i):Z57 x=1:=by
      apply (Z57_bit hr hi x).resolve_left; intro z
      obtain ⟨nz,j⟩:=each mx
      have q:=q_at_index hd ev top x nz; rw [j] at q
      have w:=(index_meaning hd ev top x nz).2.2; rw [j] at w
      have a:=aux_weight_formula hk ev hf hi ell hr empty x nz
      change auxWeight x=(if halfBit x.val=0 then 40-(wt x.val:ℤ)+8*Z57 x else (wt x.val:ℤ)-12) at a
      rw [q,z,w] at a
      have positive:0≤auxWeight x:=by
        rw [←obs_weight]; apply Finset.sum_nonneg; intro t _
        have p:=L_nonneg hd ev t; simp [L,colMass,empty] at p
        exact mul_nonneg p (Int.natCast_nonneg _)
      have ne:auxWeight x≠0:=fun e=>nz (aux_zero_injective hk hd ev hf hi ell hr empty x e)
      rcases it with rfl|rfl <;> norm_num at a <;> omega
    unfold flags57 A57; rw [Finset.sum_congr rfl row]; simp
  · intro i
    have lo:=Finset.sum_nonneg (s:=bucket C i) (fun x _=>show 0≤Z57 x by rcases Z57_bit hr hi x with e|e <;> omega)
    have up:=Finset.sum_le_sum (s:=bucket C i) (fun x _=>show Z57 x≤1 by rcases Z57_bit hr hi x with e|e <;> omega)
    exact ⟨lo,by simpa [A57,flags57] using up⟩
end Binary57.Marks
