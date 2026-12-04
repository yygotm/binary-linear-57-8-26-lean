import Binary57.OddAuxFrame

namespace Binary57.EightOdd.ModelInput
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2450000

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 8}
  {L:Submodule F (Word 6)} (H:ModelInput T L)

include H in
theorem odd_eval_cap (p:Word 6):wt (T.eval p)≤6:=by
  obtain ⟨x,rfl⟩:=H.E.surjective p
  rw [←permute_weight H.perm (T.eval (H.E x)),H.eval]
  exact (by decide +kernel : ∀ x:Word 6,wt (blockEmbed x)≤6) x

theorem odd_inside_weights (p:L):
    wt (H.value p)=0∨wt (H.value p)=2∨wt (H.value p)=4∨wt (H.value p)=6:=by
  have m:oddSpace (blockEmbed H.u) (blockEmbed H.v) (H.value p):=(H.value_mem _).mp ⟨p,rfl⟩
  have w:
      ∀ x:Word 8,dot firstThree x=0→dot fullEight x=0→wt x=0∨wt x=2∨wt x=4∨wt x=6:=by decide +kernel
  exact w _ m.1 m.2.1

theorem odd_mass_inside (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (inj:Function.Injective T.eval)
    (h:Fin 3) (Q:L→F)
    (lawL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks (5+h.val) p.val)
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks (5+h.val) p)
    (ns:D.markSum≠0) (s:D.qBase D.markSum=1):
    ∃ p:L,p.val=D.markSum ∧ wt (H.value p)=(if h=1 then 2 else 6) ∧ Q p=(if h=1 then 1 else 0):=by
  have e:=D.aux24_nonsingular_weight hk ev br hi hr empty T L Q (5+h.val)
    lawL lawO D.markSum ns s
  rw [if_pos rfl] at e
  have eps0:eps (5+h.val)=if h=1 then -1 else 1:=
    (by decide : ∀ h:Fin 3,eps (5+h.val)=if h=1 then -1 else 1) h
  have cap:=H.odd_eval_cap D.markSum
  have k:D.markSum∈L:=by
    by_contra k
    rw [dif_neg k,eps0] at e
    by_cases a:h=1
    · rw [if_pos a] at e
      have w:wt (T.eval D.markSum)=0:=by omega
      exact ns (inj ((hammingNorm_eq_zero.mp w).trans T.eval.map_zero.symm))
    · rw [if_neg a] at e
      omega
  let p:L:=⟨D.markSum,k⟩
  rw [dif_pos k,eps0,←H.value_weight p] at e
  have l:wt (H.value p)≤6:=(H.value_weight p).trans_le cap
  refine ⟨p,rfl,?_⟩
  by_cases a:h=1
  · simp only [a,ite_true] at e ⊢
    have nz:wt (H.value p)>0:=by
      by_contra! h
      apply ns
      have e:=H.value_inj ((hammingNorm_eq_zero.mp (Nat.eq_zero_of_le_zero h)).trans H.value.map_zero.symm)
      exact congrArg Subtype.val e
    rcases Binary60.Low.bitCases (Q p) with b|b
    · rw [show Q ⟨D.markSum,k⟩=0 from b,ZMod.val_zero] at e
      omega
    · rw [show Q ⟨D.markSum,k⟩=1 from b,ZMod.val_one] at e
      exact ⟨by omega,b⟩
  · simp only [a,ite_false] at e ⊢
    rcases Binary60.Low.bitCases (Q p) with b|b
    · rw [show Q ⟨D.markSum,k⟩=0 from b,ZMod.val_zero] at e
      exact ⟨by omega,b⟩
    · rw [show Q ⟨D.markSum,k⟩=1 from b,ZMod.val_one] at e
      omega

theorem odd_nonsingular_weights (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (h:Fin 3) (Q:L→F)
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (lawL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks (5+h.val) p.val)
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks (5+h.val) p)
    (p:L) (ns:p.val≠D.markSum):
    (wt (H.value p)=2→Q p=0)∧(wt (H.value p)=6→Q p=1):=by
  have q (b:wt (H.value p)=2∨wt (H.value p)=6):
      (wt (H.value p):ℤ)=2+4*(Q p).val:=by
    have ww:=H.value_weight p
    have e:=par p.val
    rw [if_pos p.property,add_zero] at e
    change ((wt (T.eval p.val)/2:ℕ):F)=D.qBase p.val at e
    rw [←ww] at e
    have a:D.qBase p.val=1:=by rcases b with s|s <;> rw [s] at e <;> exact e.symm
    have n:p.val≠0:=fun r=>by
      rw [r,map_zero,show wt (0:Word 8)=0 by decide] at ww
      exact b.elim (by omega) (by omega)
    have law:=D.aux24_nonsingular_weight hk ev br hi hr empty T L Q (5+h.val)
      lawL lawO p.val n a
    rw [if_neg ns,dif_pos p.property,add_zero,←ww] at law
    exact law
  refine ⟨fun e=>?_,fun e=>?_⟩
  · have a:=q (Or.inl e)
    exact (Binary60.Low.bitCases (Q p)).resolve_right (by intro n; rw [e,n,ZMod.val_one] at a; omega)
  · have a:=q (Or.inr e)
    exact (Binary60.Low.bitCases (Q p)).resolve_left (by intro n; rw [e,n,ZMod.val_zero] at a; omega)

end Binary57.EightOdd.ModelInput
