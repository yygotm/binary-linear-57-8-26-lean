import Binary57.ZeroMarkCounts
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57} (D:Chart C 6 2)

 
theorem no_zero_eleven_fifteen (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (hf:full C) (hi:Function.Injective (column C))
    (empty:nonsing C=∅) (m:D.nConst=11 ∨ D.nConst=15) : D.markSum≠0 := by
  intro s
  obtain ⟨h,hh,size⟩:∃ h:ℕ,(h=5 ∨ h=7) ∧ D.nConst=2*h+1:=by
    rcases m with m|m; exact ⟨5,Or.inl rfl,m⟩; exact ⟨7,Or.inr rfl,m⟩
  obtain ⟨g16,b4,bBit⟩:=D.zero_small_profile hk hd ev br hr hf hi empty h hh size s
  let b:=D.excess; let g:=D.auxG h
  have bz:b 0=0:=by simp [b,excess,auxD]
  have sq:(∑ x,(b x)^2)=4:=by
    have p (x:Word 6):(b x)^2=b x:=by rcases bBit x with z|z <;> change D.excess x^2=D.excess x <;> rw [z] <;> decide
    simp_rw [p]; exact b4
  have stats:=D.eval_moments hr b bz
  change (∑ y,b y)=4 at b4; rw [b4,sq] at stats
  have splitD (p:Word 6):D.multEval D.auxD p=D.multEval (fun y=>((g y).val:ℤ)) p+2*D.multEval b p:=by
    have row (x:Word 6):D.auxD x*((D.quotientPair x p).val:ℤ)=((g x).val:ℤ)*((D.quotientPair x p).val:ℤ)+2*(b x*((D.quotientPair x p).val:ℤ)):=by
      by_cases z:x=0
      · subst x; simp
      · have par:=congrArg (fun t:F=>(t.val:ℤ)) (D.aux_parity hk ev br hr h size x z)
        change ((D.auxD x:F).val:ℤ)=((g x).val:ℤ) at par; rw [ZMod.val_intCast] at par
        have t:D.auxD x=((g x).val:ℤ)+2*b x:=by change _=_+2*(D.auxD x/2); omega
        linear_combination ((D.quotientPair x p).val:ℤ)*t
    unfold multEval; simp_rw [row]; rw [Finset.sum_add_distrib,←Finset.mul_sum]
  have div8 (p:Word 6):8∣D.multEval (fun x=>((g x).val:ℤ)) p:=by
    have cv:=cut16 g (D.aux_quadratic ev h) g16 (D.quotientPair p)
    have sym (x:Word 6):D.quotientPair p x=D.quotientPair x p:=dot_comm _ _
    have eq:(∑ x:Word 6,((g x).val:ℤ)*(D.quotientPair p x).val)=D.multEval (fun x=>((g x).val:ℤ)) p:=by
      apply Finset.sum_congr rfl; intro x _; rw [sym x]
    rwa [eq] at cv
  have cap (p:Word 6):0≤D.multEval b p ∧ D.multEval b p≤4:=by
    have atx (x:Word 6):0≤b x*((D.quotientPair x p).val:ℤ) ∧ b x*((D.quotientPair x p).val:ℤ)≤b x:=by
      have bit:b x=0 ∨ b x=1:=bBit x
      have scalar:∀ t:F,∀ i:ℤ,i=0 ∨ i=1 → 0 ≤ i*(t.val:ℤ) ∧ i*(t.val:ℤ) ≤ i:=by
        intro t i k; rcases k with rfl|rfl <;> rcases Binary60.Low.bitCases t with rfl|rfl <;> decide
      exact scalar _ _ bit
    have l:=Finset.sum_nonneg (s:=Finset.univ) (fun x _=>(atx x).1)
    have u:=Finset.sum_le_sum (s:=Finset.univ) (fun x _=>(atx x).2)
    exact ⟨l,u.trans b4.le⟩
  have formula:=(D.zero_sum_spectrum hk ev br hr hf h size (by omega) s).2
  have pt (p:Word 6):4*D.multEval b p-(D.multEval b p)^2=4*((D.qBase p).val:ℤ):=by
    by_cases z:p=0
    · subst p; rw [show D.multEval b 0=0 by simp only [multEval,map_zero,ZMod.val_zero,Nat.cast_zero,mul_zero,Finset.sum_const_zero],show D.qBase 0=0 by simp [qBase,halfBit]]; decide
    have t:=formula p z; rw [splitD] at t; obtain ⟨k,kEq⟩:=div8 p; have bound:=cap p
    rcases Binary60.Low.bitCases (D.qBase p) with q|q
    · rw [q,ZMod.val_zero] at t ⊢
      rcases (show D.multEval b p=0 ∨ D.multEval b p=4 by omega) with eq|eq <;> rw [eq] <;> decide
    · rw [q,ZMod.val_one] at t ⊢; rw [show D.multEval b p=2 by omega]; decide
  have sum:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>pt x)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,stats.1,stats.2] at sum
  have gauss:=D.sign_plane hk ev (by omega : delta C≠128); rw [br] at gauss
  have v (x:Word 6):sign (D.qBase x)=1-2*((D.qBase x).val:ℤ):=(by decide : ∀ t:F,sign t=1-2*(t.val:ℤ)) _
  simp only [v,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    show Fintype.card (Word 6)=64 by decide,nsmul_eq_mul,mul_one] at gauss; omega
end Binary57.Chart
