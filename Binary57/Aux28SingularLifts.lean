import Binary57.SixAuxKernel
import Binary57.MarkSumMembership
import Binary57.SixAuxNoSix
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem aux28_singular_kernel {n h:ℕ}
    (T:ExcessEvaluation D n) (Q:Word 6→F)
    (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (s:D.qBase D.markSum=0)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x) :
    ∀ x:T.eval.ker,D.qBase x.val=0 := by
  intro x
  by_cases z:x.val=0
  · rw [z]
    simp [qBase,halfBit]
  obtain h|h:=D.aux28_kernel_sign T Q hk ev br hi hr empty law x z
  · exact h
  · rw [h.1,s]

theorem two_kernel_perp_high (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (K:Submodule F (Word 6))
    (dim:Module.finrank F K=2) (q:∀ y:K,D.qBase y.val=0)
    (x:Word 6) (nx:x∉K) (ort:∀ y:K,D.quotientPair y.val x=0) :
    D.qBase x=1 := by
  apply (Binary60.Low.bitCases _).resolve_left
  intro x0
  let U:K×F→ₗ[F] Word 6:=K.subtype.coprod ((LinearMap.id : F→ₗ[F] F).smulRight x)
  have u (a:K) (t:F):U (a,t)=a.val+t • x:=rfl
  have inj:Function.Injective U:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro ⟨y,t⟩ z
    rw [u] at z
    rcases Binary60.Low.bitCases t with e|e
    · rw [e,zero_smul,add_zero] at z
      exact Prod.ext (Subtype.ext z) e
    · rw [e,one_smul] at z
      exact (nx ((add_eq_zero_iff_eq _ _).mp z ▸ y.property)).elim
  have all (y:U.range):D.qBase y.val=0:=by
    obtain ⟨⟨a,b⟩,e⟩:=y.property
    rw [←e,u]
    rcases Binary60.Low.bitCases b with bz|bo
    · rw [bz,zero_smul,add_zero,q]
    · rw [bo,one_smul,D.base_add_symm ev,q,x0,ort,zero_add,add_zero]
  have cap:=D.elliptic_singular_size hk ev br hr U.range all
  have bc:Fintype.card K=4:=by rw [Module.card_eq_pow_finrank (K:=F),dim]; decide
  have eq:=@Fintype.card_congr (K×F) U.range inferInstance (Subtype.fintype (Membership.mem U.range))
    (LinearEquiv.ofInjective U inj).toEquiv
  rw [Fintype.card_prod,bc,show Fintype.card F=2 by decide] at eq
  omega

 


theorem two_kernel_lifts (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (K:Submodule F (Word 6))
    (dim:Module.finrank F K=2) (q:∀ y:K,D.qBase y.val=0)
    (x:Word 6) (nx:x∉K) :
    (∑ y:K,if D.qBase (x+y.val)=0 then (1:ℤ) else 0)=
      if ∀ y:K,D.quotientPair y.val x=0 then 0 else 2 := by
  by_cases h:∀ y:K,D.quotientPair y.val x=0
  · rw [if_pos h]
    have w:=D.two_kernel_perp_high hk ev br hr K dim q x nx h
    have z (y:K):D.qBase (x+y.val)=1:=by
      rw [D.base_add ev,w,q,h,add_zero,add_zero]
    simp only [z,one_ne_zero,ite_false,Finset.sum_const_zero]
  · rw [if_neg h]
    let l:K→+F:=((D.quotientPair x).comp K.subtype).toAddMonoidHom
    have l0:l≠0:=by
      intro e
      apply h
      intro y
      have er:=congrArg (fun f:K→+F=>f y) e
      change D.quotientPair x y.val=0 at er
      exact (dot_comm _ _).trans er
    have f (y:K):sign (D.qBase (x+y.val))=sign (D.qBase x)*sign (l y):=by
      rw [D.base_add_symm ev,q,add_zero,sign_add]
      rfl
    have s:(∑ y:K,sign (D.qBase (x+y.val)))=0:=by
      simp only [f,←Finset.mul_sum,char_sum,if_neg l0,mul_zero]
    have t (b:F):sign b=2*(if b=0 then (1:ℤ) else 0)-1:=(by decide : ∀ b:F,sign b=2*(if b=0 then (1:ℤ) else 0)-1) b
    have card:Fintype.card K=4:=by rw [Module.card_eq_pow_finrank (K:=F),dim]; decide
    simp only [t,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,card,nsmul_eq_mul,mul_one,Nat.cast_ofNat] at s
    omega

end Binary57.Chart
