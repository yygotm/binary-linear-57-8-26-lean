import Binary57.SquaredScalarWalsh
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {C:BinaryCode 57} (D:Chart C 6 2)

 

theorem pair_moment_walsh (hi:Function.Injective (column C)) (l:Word 2→+F)
    (even:2∣(D.group l).card) (p:Word 6→+F) :
    let n:ℤ:=(D.group l).card
    let X:=∑ x:Word 6,(((D.signedGroup l x)^2-n)/2)*sign (p x)
    0≤X ∧ X≤(if p=0 then 0 else 64*(n/2)) := by
  dsimp only
  let S:=D.group l
  let n:ℤ:=S.card
  let r (i j:Fin 57):ℤ:=if i≠j ∧ D.phase i+D.phase j=p then 1 else 0
  let a (i:Fin 57):Finset (Fin 57):=S.filter (fun j=>i≠j ∧ D.phase i+D.phase j=p)
  have degree (i:Fin 57):(a i).card≤1:=by
    apply Finset.card_le_one.mpr
    intro j x k y
    obtain ⟨jS,_,jp⟩:=Finset.mem_filter.mp x
    obtain ⟨kS,_,kp⟩:=Finset.mem_filter.mp y
    exact D.phase_inj hi l jS kS (add_left_cancel (jp.trans kp.symm))
  have diag (i:Fin 57):D.phase i+D.phase i=0:=by
    apply AddMonoidHom.ext; intro x
    exact (by decide : ∀ a:F,a+a=0) _
  have bpos:0≤∑ i∈S,∑ j∈S,r i j:=by
    exact Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>by unfold r; split <;> omega))
  have bcap:(∑ i∈S,∑ j∈S,r i j)≤(if p=0 then 0 else n):=by
    by_cases z:p=0
    · rw [if_pos z]
      apply Finset.sum_nonpos; intro i iS
      apply Finset.sum_nonpos; intro j jS
      unfold r
      split
      · rename_i q
        have eq:D.phase i=D.phase j:=by
          apply AddMonoidHom.ext; intro x
          have e:=DFunLike.congr_fun (q.2.trans z) x
          exact (by decide : ∀ a b:F,a+b=0→a=b) _ _ e
        exact False.elim (q.1 (D.phase_inj hi l iS jS eq))
      · norm_num
    · rw [if_neg z]
      have eq (i:Fin 57):(∑ j∈S,r i j)=((a i).card:ℤ):=by
        simp [r,a,Finset.sum_filter]
      simp only [eq]
      have t := Finset.sum_le_sum (s:=S) (fun i _=>show ((a i).card:ℤ)≤1 by exact_mod_cast degree i)
      simpa [n] using t
  have square (x:Word 6):(D.signedGroup l x)^2-n=
       ∑ i∈S,∑ j∈S,if i≠j then sign (D.phase i x)*sign (D.phase j x) else 0 := by
    have entry (i j:Fin 57):sign (D.phase i x)*sign (D.phase j x)=
        (if i≠j then sign (D.phase i x)*sign (D.phase j x) else 0)+(if i=j then 1 else 0):=by
      by_cases h:i=j
      · subst i; simp only [ne_eq,not_true_eq_false,ite_true,ite_false,zero_add,←pow_two]
        rw [pow_two]; exact sign_sq _
      · simp [h]
    change (∑ i∈S,sign (D.phase i x))^2-n=_
    rw [pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr (s₁:=S) rfl (fun i _=>Finset.sum_congr (s₁:=S) rfl (fun j _=>entry i j))]
    simp only [Finset.sum_add_distrib]
    have e(i:Fin 57) (is:i∈S):(∑ j∈S,if i=j then (1:ℤ) else 0)=1:=by
      rw [Finset.sum_ite_eq,if_pos is]
    change (_:ℤ)-n=_
    rw [Finset.sum_congr (s₁:=S) rfl e,Finset.sum_const,nsmul_eq_mul,mul_one]
    unfold n; ring
  have coeff (i j:Fin 57):
    (∑ x:Word 6,(if i≠j then sign (D.phase i x)*sign (D.phase j x) else 0)*sign (p x))=
      64*r i j := by
    by_cases h:i=j
    · simp [h,r]
    · simp only [h,ne_eq,not_false_eq_true,ite_true,←sign_add (D.phase i _) (D.phase j _)]
      change (∑ x:Word 6,sign ((D.phase i+D.phase j) x)*sign (p x))=_
      rw [char_pair,show (Fintype.card (Word 6):ℤ)=64 by decide]
      by_cases eq:D.phase i+D.phase j=p <;> simp [r,h,eq]
  have exactSum : (∑ x:Word 6,(((D.signedGroup l x)^2-n)*sign (p x)))=
      64*(∑ i∈S,∑ j∈S,r i j) := by
    simp_rw [square,Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => enter [2,i]; rw [Finset.sum_comm]
    simp only [coeff,←Finset.mul_sum]
  have ns (x:Word 6):(D.signedGroup l x)%2=n%2:=by
    have eq (i:Fin 57):sign (D.phase i x)=1-2*((D.phase i x).val:ℤ):=
      (by decide : ∀ b:F,sign b=1-2*b.val) _
    change (∑ i∈S,sign (D.phase i x))%2=n%2
    rw [Finset.sum_congr rfl (fun i _=>eq i),Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
    change (n-2*_)%2=n%2
    omega
  obtain ⟨k,hk⟩:=even
  have nEq:n=2*(k:ℤ):=by
    change ((D.group l).card:ℤ)=_
    exact_mod_cast hk
  have even_sq (x:Word 6):2*(((D.signedGroup l x)^2-n)/2)=(D.signedGroup l x)^2-n:=by
    have s:=ns x
    rw [nEq] at s
    have t:D.signedGroup l x=2*(D.signedGroup l x/2):=by omega
    have e:(D.signedGroup l x)^2=4*(D.signedGroup l x/2)^2:=by nlinarith only [t,congrArg (fun y:ℤ=>y^2) t]
    rw [e,nEq]; omega
  have scale : 2*(∑ x:Word 6,(((D.signedGroup l x)^2-n)/2)*sign (p x))=
      64*(∑ i∈S,∑ j∈S,r i j) := by
    rw [Finset.mul_sum,←exactSum]
    apply Finset.sum_congr rfl
    intro x mx; rw [←mul_assoc,even_sq]
  change 0≤(∑ x:Word 6,(((D.signedGroup l x)^2-n)/2)*sign (p x)) ∧
    (∑ x:Word 6,(((D.signedGroup l x)^2-n)/2)*sign (p x))≤(if p=0 then 0 else 64*(n/2))
  by_cases h:p=0
  · rw [if_pos h] at bcap ⊢; omega
  · rw [if_neg h] at bcap ⊢; omega
end Binary57.Chart
