import Binary57.AuxiliaryEvenKernel
import Binary57.ExactAuxProfile
import Binary57.ExcessEvaluation
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem eight_aux_spectrum (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (hf:full C)
    (h:ℕ) (m:D.nConst=2*h+1) (ns:D.markSum≠0) (mg:mass (D.auxG h)=24) :
    ∃ (L:Submodule F (Word 6)) (Q:L→F),Module.finrank F L=4 ∧ degreeLE 2 Q ∧ Q 0=0 ∧
      (∑ u:L,sign (Q u))=4*sign (D.auxG h 0) ∧
      (∀ p:L,p.val≠0→D.multEval D.excess p.val=
        2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks h p.val) ∧
      (∀ p∉L,D.multEval D.excess p=
        2+2*((D.qBase p).val:ℤ)+4*D.signedMarks h p) := by
  obtain ⟨L,Q,r,q0,deg,g,inL,outL⟩:=D.eval_aux_twenty_four hr (D.auxG h) (D.aux_quadratic ev h) mg
  refine ⟨L,Q,r,deg,q0,g,fun p np=>?_,fun p np=>?_⟩
  · have h0:=D.aux_eval19 hk ev br hr hf h m ns p.val np
    rw [D.eval_decomposition hk ev br hr h m,inL p np] at h0
    omega
  · have n0:p≠0:=fun q=>np (q ▸ L.zero_mem)
    have h0:=D.aux_eval19 hk ev br hr hf h m ns p n0
    rw [D.eval_decomposition hk ev br hr h m,outL p np] at h0
    omega

theorem eight_aux_embedding (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (hf:full C) (hi:Function.Injective (column C)) (empty:nonsing C=∅)
    (h:ℕ) (lo:5≤h) (up:h≤7) (m:D.nConst=2*h+1) (ns:D.markSum≠0)
    (mg:mass (D.auxG h)=24) :
    ∃ (T:ExcessEvaluation D 8) (L:Submodule F (Word 6)) (Q:L→F),
      Module.finrank F L=4 ∧ degreeLE 2 Q ∧ Q 0=0 ∧ (∑ u:L,sign (Q u))=4*sign (D.auxG h 0) ∧
      D.qBase D.markSum=1 ∧ (∀ i,D.auxG h (T.point i)=0) ∧
      (∀ x,2∣wt (T.eval x)) ∧
      (∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
        2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks h p.val) ∧
      (∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks h p) ∧
      (∀ p,((wt (T.eval p)/2:ℕ):F)=D.qBase p+(if p∈L then 0 else 1)) ∧
      (∀ p,T.eval p=0→p=0 ∨ (p=D.markSum ∧ h=6 ∧ p∉L)) := by
  obtain ⟨n,bit,profile⟩:=D.excess_support_profile hk hd ev br hr hf hi empty h (by omega) up m ns (Or.inl mg)
  have profiles:=profile mg
  rw [if_neg (by omega : h≠4),mg] at n
  obtain ⟨T⟩:=ExcessEvaluation.exists_of_bits D 8 bit (n.trans (by decide))
  obtain ⟨L,Q,r,deg,q0,g,inL,outL⟩:=D.eight_aux_spectrum hk ev br hr hf h m ns mg
  have atIn (p:L) (np:p.val≠0): (wt (T.eval p.val):ℤ)=
        2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks h p.val:=(T.eval_weight _).trans (inL p np)
  have atOut (p:Word 6) (np:p∉L): (wt (T.eval p):ℤ)=
       2+2*((D.qBase p).val:ℤ)+4*D.signedMarks h p:=(T.eval_weight _).trans (outL p np)
  have even (p:Word 6):2∣wt (T.eval p):=by
    by_cases z:p=0
    · simp [z,wt]
    · by_cases e:p∈L
      · have t:=atIn ⟨p,e⟩ z; change (wt (T.eval p):ℤ)=_ at t; omega
      · have t:=atOut _ e; omega
  have disj (i:Fin 8):D.auxG h (T.point i)=0:=by
    apply (Binary60.Low.bitCases _).resolve_right
    intro v
    have pp:T.point i∈Binary60.Low.supp (D.auxG h):=Binary60.Low.mem_supp.mpr (v ▸ one_ne_zero)
    have a:=Finset.single_le_sum (f:=D.excess) (s:=Binary60.Low.supp (D.auxG h))
      (fun x _=>by rcases bit x with e|e <;> rw [e] <;> decide) pp
    rw [T.complete,if_pos (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),profiles.2] at a
    omega
  have par (p:Word 6):((wt (T.eval p)/2:ℕ):F)=D.qBase p+(if p∈L then 0 else 1):=by
    by_cases z:p=0
    · subst p; rw [if_pos L.zero_mem,map_zero,show D.qBase 0=0 by simp [qBase,halfBit]]
      decide
    · have e: (wt (T.eval p)/2:ℕ)%2 =
          ((D.qBase p).val+(if p∈L then 0 else 1))%2:=by
        by_cases mp:p∈L
        · have t:=atIn ⟨p,mp⟩ z
          change (wt (T.eval p):ℤ)=2*((D.qBase p).val:ℤ)+4*(Q ⟨p,mp⟩).val+4*D.signedMarks h p at t
          rw [if_pos mp]
          omega
        · have t:=atOut _ mp
          rw [if_neg mp]
          omega
      have t:=congrArg (fun k:ℕ=>(k:F)) e
      rw [ZMod.natCast_mod,ZMod.natCast_mod,Nat.cast_add,ZMod.natCast_zmod_val] at t
      by_cases pL:p∈L <;> simpa only [pL,ite_true,ite_false,Nat.cast_zero,Nat.cast_one] using t
  refine ⟨T,L,Q,r,deg,q0,g,profiles.1,disj,even,atIn,atOut,par,fun p tp=>?_⟩
  by_cases pm:p∈L
  · exact Or.inl (D.no_kernel_inside ev hr T.eval L par p tp pm)
  · right
    have h0:=atOut p pm
    rw [tp,show wt (0:Word 8)=0 by decide,Nat.cast_zero] at h0
    have zmark:D.planeMarkMass p≥0:=Finset.sum_nonneg (fun x _=>by unfold atom; split <;> decide)
    have ps:p=D.markSum:=by
      by_contra non
      rw [signedMarks,atom,if_neg non,mul_zero,add_zero] at h0
      omega
    refine ⟨ps,?_,pm⟩
    have he:h%2=0:=by
      by_contra k
      rw [signedMarks,ps,atom,if_pos rfl,mul_one,eps,if_neg k,←ps] at h0
      omega
    omega

end Binary57.Chart
