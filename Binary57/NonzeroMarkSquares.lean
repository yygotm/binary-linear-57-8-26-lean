import Binary57.ZeroMarkTransform
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57} (D:Chart C 6 2)

 
def markCorrection (e q z:ℤ) := 64 + e*(256+64*q+128*z)

theorem nonzero_sum_squares (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (hf:full C) (hi:Function.Injective (column C)) (empty:nonsing C=∅)
    (h:ℕ) (m:D.nConst=2*h+1) (hs:D.markSum≠0) :
    16*((36+rho h)^2+∑ y,(D.auxD y)^2) = 63*256+144*36+320*D.nConst+
      markCorrection (eps h) ((D.qBase D.markSum).val:ℤ) (D.planeMarkMass D.markSum) := by
  let corr:=markCorrection (eps h) ((D.qBase D.markSum).val:ℤ) (D.planeMarkMass D.markSum)
  have ep:(eps h)^2=1:=by unfold eps; split <;> decide
  have row (p:Word 6) (np:p≠0): (D.multEval D.auxD p)^2=
      256+144*((D.qBase p).val:ℤ)+320*D.planeMarkMass p+(if p=D.markSum then corr else 0):=by
    rw [D.aux_eval19 hk ev br hr hf h m hs p np]
    have base:(16+4*((D.qBase p).val:ℤ)+8*D.planeMarkMass p)^2=
        256+144*((D.qBase p).val:ℤ)+320*D.planeMarkMass p:=by
      rcases Binary60.Low.bitCases (D.qBase p) with q|q
      · rw [q,ZMod.val_zero,D.mark_mass_indicator hi hr]; split <;> decide
      · rw [D.mark_singular hk ev br hi hr empty p q,q,ZMod.val_one]; decide
    by_cases eq:p=D.markSum
    · subst p; simp only [signedMarks,atom,ite_true,mul_one,corr,markCorrection]
      linear_combination base+64*ep
    · simp only [signedMarks,atom,Ne.symm eq,eq,ite_false,mul_zero,add_zero]; exact base
  have qsum:(∑ p:Word 6,((D.qBase p).val:ℤ))=36:=by
    have e:=D.sign_plane hk ev (by omega : delta C≠128); rw [br] at e
    have q (p:Word 6):sign (D.qBase p)=1-2*((D.qBase p).val:ℤ):=(by decide : ∀ t:F,sign t=1-2*(t.val:ℤ)) _
    simp only [q,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,show Fintype.card (Word 6)=64 by decide,
      nsmul_eq_mul,mul_one,←Finset.mul_sum] at e; omega
  let off:=Finset.univ.erase (0:Word 6)
  have cut (f:Word 6→ℤ):(∑ p∈off,f p)+f 0=∑ p:Word 6,f p:=Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have c:=cut (fun p=>(D.multEval D.auxD p)^2); have q:=cut (fun p=>((D.qBase p).val:ℤ)); have a:=cut D.planeMarkMass
  have w:=D.eval_moments hr D.auxD (by simp [auxD]); rw [D.aux_mass19 hk ev br hr hf h m hs] at w
  rw [w.2,show D.multEval D.auxD 0=0 by simp [multEval]] at c
  rw [qsum,show D.qBase 0=0 by simp [qBase,halfBit],ZMod.val_zero] at q; rw [D.no_origin_mark hr hf,D.mark_mass_total] at a
  have t:=Finset.sum_congr (s₁:=off) rfl (fun p hp=>row p (Finset.mem_erase.mp hp).1)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at t
  have cnt:off.card=63:=by simp [off,Finset.card_erase_of_mem,show Fintype.card (Word 6)=64 by decide]
  have mem:D.markSum∈off:=Finset.mem_erase.mpr ⟨hs,Finset.mem_univ _⟩
  rw [cnt,Finset.sum_ite_eq',if_pos mem] at t; change _=_+corr; omega
end Binary57.Chart
