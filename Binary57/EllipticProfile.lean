import Binary57.EllipticFlagBuckets
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 880000
variable {C:BinaryCode 57}

def wtRow (i:ℕ):ℤ:=26+2*i
def signRow (i:ℕ):ℤ:=if i%2=0 then -1 else 1
def bRow (i:ℕ) (z:ℤ):ℤ:=if i%2=0 then wtRow i-12 else 40-wtRow i+8*z
def hRow (i:ℕ) (z:ℤ):ℤ:=7+signRow i*(56-2*wtRow i)-16*z

theorem joint_congr (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0) (top:∀ x:C,wt x.val≤44)
    (g:ℕ→ℤ→ℤ) (f:C→ℤ) (agree:∀ x:C,x≠0 → f x=g (wtIndex x) (Z57 x)) :
    (∑ x:C,f x)=f 0+∑ i∈Finset.range 10,(A57 C i*g i 0+flags57 C i*(g i 1-g i 0)) := by
  have z:=Finset.sum_erase_add (Finset.univ:Finset C) f (Finset.mem_univ 0)
  have h:=Finset.sum_congr (s₁:=Finset.univ.erase (0:C)) rfl (fun x hx=>agree x (Finset.mem_erase.mp hx).1)
  rw [h,joint_sum hd ev hi hr top] at z; omega

theorem profile_values (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44) (x:C) (nz:x≠0) :
    chi x=signRow (wtIndex x) ∧ auxWeight x=bRow (wtIndex x) (Z57 x) ∧ transform H57 x=hRow (wtIndex x) (Z57 x) := by
  have eq:(wt x.val:ℤ)=wtRow (wtIndex x):=by unfold wtRow; exact_mod_cast (index_meaning hd ev top x nz).2.2
  have q:=q_at_index hd ev top x nz; have b:=aux_weight_formula hk ev hf hi ell hr empty x nz
  have h:=H57_spectrum hk ev hf hi ell hr empty x nz; rw [eq] at h b
  have chiEq:chi x=signRow (wtIndex x):=by unfold chi signRow; rw [q]; split_ifs <;> decide
  refine ⟨chiEq,?_,?_⟩
  · unfold bRow; by_cases p:wtIndex x%2=0
    · simp only [p,ite_true] at q ⊢; rw [q,if_neg (by decide : (1:F)≠0)] at b; exact b
    · simp only [p,ite_false] at q ⊢; rw [q,if_pos rfl] at b; exact b
  · simpa [hRow,chiEq] using h

theorem weights_and_flags (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44) :
    let A:=A57 C; let M:=flags57 C
    A 9=0 ∧ A 4=1 ∧ M 1+M 3+M 5+A 7=57 ∧
      M 3+2*M 5=75-2*A 4-3*A 7 ∧ -12+16*A 4-2*A 7+2*(M 3-A 3)≥0 := by
  have vals:=profile_values hk hd ev hf hi ell hr empty top
  have tZ:=joint_congr hd ev hi hr top (fun _ z=>z) Z57 (fun _ _=>rfl)
  have tB:=joint_congr hd ev hi hr top (fun i z=>bRow i z^2) (fun x=>(auxWeight x)^2) (fun x nz=>congrArg (·^2) (vals x nz).2.1)
  have tH:=joint_congr hd ev hi hr top (fun i z=>hRow i z^3) (fun x=>(transform H57 x)^3) (fun x nz=>congrArg (·^3) (vals x nz).2.2)
  have sumZ:(∑ x:C,Z57 x)=57:=by simpa [Z57] using (col_total (C:=C) Finset.univ)
  rw [sumZ,Z57_zero hr hf] at tZ
  rw [(auxiliary_moments hk hd ev hf hi ell hr empty top).2,show auxWeight (0:C)=0 by simp [auxWeight,dot]] at tB
  rw [H57_zero_spectrum hk ev hf hi ell hr empty] at tH
  have non:=cubic_positive hk hr H57 (H57_positive hd ev); rw [tH] at non
  obtain ⟨out,heavy,lim⟩:=flag_shape hk hd ev hf hi ell hr empty top
  obtain ⟨j,a,b,c,s,f,u,v⟩:=distribution13 hk hd ev hf hi ell hr empty top
  have zp:0≤A57 C 9:=Int.natCast_nonneg _; have dp:0≤A57 C 7:=Int.natCast_nonneg _
  have zj:0≤A57 C 4:=Int.natCast_nonneg _
  have cap:flags57 C 3≤A57 C 3:=(lim 3).2
  have z0:=out 0 (by decide); have z2:=out 2 (by decide); have z4:=out 4 (by decide)
  have z6:=out 6 (by decide); have z8:=out 8 (by decide)
  have d:=heavy 7 (Or.inl rfl); have e:=heavy 9 (Or.inr rfl)
  norm_num [Finset.sum_range_succ,z0,z2,z4,z6,z8,d,e,wtRow,bRow,signRow,hRow,a,b,c,s,f,u,v] at tZ tB non
  dsimp only; constructor <;> omega
end Binary57.Marks
