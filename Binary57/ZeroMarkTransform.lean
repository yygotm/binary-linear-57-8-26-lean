import Binary57.PlaneEvaluation
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
variable {C:BinaryCode 57} (D:Chart C 6 2)
theorem no_origin_mark (hr:Module.finrank F (radical C)=2) (hf:full C):D.planeMarkMass 0=0:=by
  unfold planeMarkMass; apply Finset.sum_eq_zero; intro i mi
  have sm:i∈selected C:=marked_group D hr ▸ mi
  simp [atom,Ne.symm (D.frequency_ne hf i (Finset.mem_filter.mp sm).2)]

theorem mark_singular (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hi:Function.Injective (column C))
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (x:Word 6) (q:D.qBase x=1):D.planeMarkMass x=0:=by
  rw [D.mark_mass_indicator hi hr]; apply if_neg; intro hit
  obtain ⟨i,mi,rfl⟩:=Finset.mem_image.mp hit; have sel:i∈selected C:=marked_group D hr ▸ mi
  let z:=D.coords.symm (rep C i); have eq:D.word z.1 z.2=rep C i:=D.coords.apply_symm_apply _
  have v:=D.q_descends hk ev (by omega : delta C≠128) z.1 z.2
  change halfBit (D.word z.1 z.2).val=D.qBase (D.frequency i) at v
  rw [eq,q] at v; have mem:i∈nonsing C:=Finset.mem_filter.mpr ⟨sel,v⟩
  rw [empty] at mem; exact Finset.notMem_empty _ mem

theorem zero_sum_spectrum (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (hf:full C) (h:ℕ) (m:D.nConst=2*h+1)
    (odd:h%2=1) (zero:D.markSum=0) :
    (∑ y,D.auxD y)=20+rho h ∧ ∀ t:Word 6,t≠0 →
      D.multEval D.auxD t=8+4*((D.qBase t).val:ℤ)+8*D.planeMarkMass t := by
  have plus:eps h=1:=by simp [eps,odd]
  have y0:D.signedMarks h 0=1:=by simp [signedMarks,D.no_origin_mark hr hf,plus,zero,atom]
  have orig:=D.aux_ft hk ev br hr h m 0
  rw [y0] at orig
  have mass:(∑ y,D.auxD y)=20+rho h:=by simp [FT,pk,pq,qBase,halfBit,sign] at orig; omega
  refine ⟨mass,?_⟩; intro t nt
  have yt:D.signedMarks h t=D.planeMarkMass t:=by simp [signedMarks,zero,atom,nt]
  have s:=D.mult_eval_bits D.auxD t; rw [mass,D.aux_ft hk ev br hr h m,yt,if_neg nt] at s
  have v:2*((D.qBase t).val:ℤ)=1-D.pq t:=(by decide : ∀ b:F,2*(b.val:ℤ)=1-sign b) _; omega

theorem zero_sum_squares (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (hf:full C) (hi:Function.Injective (column C)) (empty:nonsing C=∅)
    (h:ℕ) (m:D.nConst=2*h+1) (odd:h%2=1) (zero:D.markSum=0) :
    16*((20+rho h)^2+∑ y,(D.auxD y)^2)=63*64+80*36+192*D.nConst := by
  obtain ⟨mass,atp⟩:=D.zero_sum_spectrum hk ev br hr hf h m odd zero
  have row (p:Word 6) (np:p≠0): (D.multEval D.auxD p)^2=64+80*((D.qBase p).val:ℤ)+192*D.planeMarkMass p:=by
    rw [atp p np]
    rcases Binary60.Low.bitCases (D.qBase p) with q|q
    · rw [q,ZMod.val_zero,D.mark_mass_indicator hi hr]; split <;> decide
    · rw [D.mark_singular hk ev br hi hr empty p q,q,ZMod.val_one]; decide
  have q0:D.qBase 0=0:=by simp [qBase,halfBit]
  have qsum:(∑ p:Word 6,((D.qBase p).val:ℤ))=36:=by
    have e:=D.sign_plane hk ev (by omega : delta C≠128); rw [br] at e
    have q (p:Word 6):sign (D.qBase p)=1-2*((D.qBase p).val:ℤ):=(by decide : ∀ t:F,sign t=1-2*(t.val:ℤ)) _
    simp only [q,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,show Fintype.card (Word 6)=64 by decide,
      nsmul_eq_mul,mul_one,←Finset.mul_sum] at e; omega
  let off:=Finset.univ.erase (0:Word 6)
  have cut (f:Word 6→ℤ):(∑ p∈off,f p)+f 0=∑ p:Word 6,f p:=Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have c:=cut (fun p=>(D.multEval D.auxD p)^2); have q:=cut (fun p=>((D.qBase p).val:ℤ)); have a:=cut D.planeMarkMass
  have w:=D.eval_moments hr D.auxD (by simp [auxD]); rw [mass] at w
  rw [w.2,show D.multEval D.auxD 0=0 by simp [multEval]] at c
  rw [qsum,q0,ZMod.val_zero] at q; rw [D.no_origin_mark hr hf,D.mark_mass_total] at a
  have t:=Finset.sum_congr (s₁:=off) rfl (fun p hp=>row p (Finset.mem_erase.mp hp).1)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at t
  have cnt:off.card=63:=by simp [off,Finset.card_erase_of_mem,show Fintype.card (Word 6)=64 by decide]
  rw [cnt] at t; omega
end Binary57.Chart
