import Binary57.AuxiliaryThirtySix
import Binary57.SecantCover
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57} (D:Chart C 6 2)

 
theorem thirtysix_cut (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (hf:full C) (h:ℕ) (lh:4≤h) (uh:h≤7) (m:D.nConst=2*h+1)
    (hs:D.markSum≠0) (mg:mass (D.auxG h)=36) :
    5≤h ∧ ∃ u:Word 6,u≠0 ∧ ∀ p,D.signedMarks h p=if p∈D.outside u then 1 else 0 := by
  obtain ⟨ne,u,nu,form⟩:=D.thirtysix_excess hk hd ev br hr hf h lh uh m hs mg
  refine ⟨by omega,u,nu,fun p=>?_⟩
  by_cases z:p=0
  · subst p; rw [D.signed_zero hr hf hs]; simp [outside]
  have eval:D.multEval D.excess p=2*((D.quotientPair u p).val:ℤ):=by
    simp only [multEval,form,mul_assoc,←Finset.mul_sum]; exact congrArg (fun a:ℤ=>2*a) (atom_obs u (fun i=>((D.quotientPair i p).val:ℤ)))
  have t:=D.aux_eval19 hk ev br hr hf h m hs p z
  rw [D.eval_decomposition hk ev br hr h m p,eval] at t
  have w:=D.eval_thirtysix hr _ (D.aux_quadratic ev h) mg p z
  simp only [outside,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases Binary60.Low.bitCases (D.qBase p) with q|q <;> rcases Binary60.Low.bitCases (D.quotientPair u p) with b|b <;>
    rcases w with w|w <;> simp only [q,b,w,ZMod.val_zero,ZMod.val_one,Nat.cast_zero,Nat.cast_one] at t ⊢ <;> norm_num at t ⊢ <;> omega

theorem thirtysix_slice (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (hf:full C) (hi:Function.Injective (column C)) (empty:nonsing C=∅)
    (h:ℕ) (lh:4≤h) (uh:h≤7) (m:D.nConst=2*h+1) (hs:D.markSum≠0) (mg:mass (D.auxG h)=36) :
    D.qBase D.markSum=0 ∧ ∃ u:Word 6,u≠0 ∧ (∑ v,D.ht u v)=8 ∧
      ((h=5 ∧ D.qBase u=1 ∧ D.aConst u=11) ∨ (h=6 ∧ D.qBase u=1 ∧ D.aConst u=12) ∨
       (h=7 ∧ D.qBase u=0 ∧ D.aConst u=15)) ∧ (h≤6 → ∃ v,D.ht u v=0) := by
  obtain ⟨bound,u,nu,cut⟩:=D.thirtysix_cut hk hd ev br hr hf h lh uh m hs mg
  have qS:D.qBase D.markSum=0:=by
    apply (Binary60.Low.bitCases _).resolve_right; intro one
    have mark:=D.mark_singular hk ev br hi hr empty D.markSum one
    have atS:=cut D.markSum
    simp [signedMarks,mark,atom,outside,one,eps] at atS
    split_ifs at atS <;> omega
  have mass:=D.signed_mass h m
  simp only [cut,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const, nsmul_eq_mul,mul_one] at mass
  have card:(D.outside u).card=if h=7 then 16 else 12:=by
    rcases (show h=5 ∨ h=6 ∨ h=7 by omega) with rfl|rfl|rfl <;> norm_num [rho] at mass ⊢ <;> omega
  have gauss:=D.outside_fourier hk ev hr (Or.inr br) u 0
  have q0:D.qBase 0=0:=by simp [qBase,halfBit]
  have gu:D.qBase u=if h=7 then 0 else 1:=by
    by_cases seven:h=7
    · rw [if_pos seven]; apply (Binary60.Low.bitCases _).resolve_right; intro one
      have bad:=D.elliptic_twelve hk ev hr br u one; rw [if_pos seven] at card; omega
    · rw [if_neg seven]; apply (Binary60.Low.bitCases _).resolve_left; intro zero
      rw [if_neg seven] at card; simp [pk,pq,br,q0,zero,nu,sign,card] at gauss
  have eval:D.multEval (D.signedMarks h) u=4*rho h:=by
    rw [←D.signed_mass h m]; unfold multEval
    apply Finset.sum_congr rfl; intro p _; rw [cut]
    split_ifs with a
    · have bit: D.quotientPair p u=1:=(dot_comm _ _).trans (Finset.mem_filter.mp a).2.2
      rw [bit]; decide
    · rw [zero_mul]
  have ae:=D.signed_eval hr h u
  rw [eval] at ae
  have atS:=cut D.markSum; rw [signedMarks] at atS; simp only [Binary57.atom,ite_true,mul_one] at atS
  have bit:=Binary60.Low.bitCases (D.quotientPair u D.markSum)
  have mark:=D.mark_mass_indicator hi hr D.markSum
  have flip:D.quotientPair D.markSum u=D.quotientPair u D.markSum:=dot_comm _ _
  rw [flip] at ae
  have vals:(h=5 ∧ D.qBase u=1 ∧ D.aConst u=11) ∨ (h=6 ∧ D.qBase u=1 ∧ D.aConst u=12) ∨
      (h=7 ∧ D.qBase u=0 ∧ D.aConst u=15):=by
    have atS':D.planeMarkMass D.markSum+eps h=(if D.quotientPair u D.markSum=1 then 1 else 0):=by
      simpa only [outside,Finset.mem_filter,Finset.mem_univ,true_and,qS] using atS
    have bounds:D.planeMarkMass D.markSum=0 ∨ D.planeMarkMass D.markSum=1:=by split_ifs at mark <;> omega
    have math:∀ h a:ℕ,∀ Y:ℤ,∀ b q:F,5≤h → h≤7 → (Y=0 ∨ Y=1) →
        Y+eps h=(if b=1 then 1 else 0) → 4*rho h=(a:ℤ)+eps h*b.val → q=(if h=7 then 0 else 1) →
        (h=5 ∧ q=1 ∧ a=11) ∨ (h=6 ∧ q=1 ∧ a=12) ∨ (h=7 ∧ q=0 ∧ a=15):=by
      intro h a Y b q low high y es ea eq; subst q
      interval_cases h <;> rcases Binary60.Low.bitCases b with rfl|rfl <;> simp only [show ((1:F).val:ℤ)=1 from rfl,show ((0:F).val:ℤ)=0 from rfl] at ea <;> norm_num [eps,rho] at es ea ⊢ <;> omega
    exact math h _ _ _ _ bound uh bounds atS' ae gu
  have height:=D.heights_plane hk ev (by omega : delta C≠128) u
  have eight:(∑ v,D.ht u v)=8:=by
    rcases vals with ⟨rfl,q,a⟩|⟨rfl,q,a⟩|⟨rfl,q,a⟩ <;> rw [m,q,a] at height <;> simp only [show ((1:F).val:ℤ)=1 from rfl,show ((0:F).val:ℤ)=0 from rfl] at height <;> norm_num at height <;> omega
  refine ⟨qS,u,nu,eight,vals,fun small=>?_⟩
  apply D.high_nonsingular_zero hk hd ev hi hr br empty
  · rcases vals with a|a|a <;> first | exact a.2.1 | omega
  · rcases vals with a|a|a <;> omega
end Binary57.Chart
