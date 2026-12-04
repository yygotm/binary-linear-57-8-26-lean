import Binary57.AuxiliaryTwentyEight
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1050000
variable {C:BinaryCode 57} (D:Chart C 6 2)

 
theorem elliptic_singular_size (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (K:Submodule F (Word 6)) (qs:∀ y:K,D.qBase y.val=0):Fintype.card K≤4:=by
  let P (x:Word 6):ℤ:=∑ y:K,D.pk y.val x
  have row (x:Word 6):0≤P x:=by
    let l:K→+F:=((D.quotientPair x).comp K.subtype).toAddMonoidHom
    have z (y:K):D.pk y.val x=sign (l y):=D.pk_symm y.val x
    change 0≤∑ y:K,D.pk y.val x; simp_rw [z]; rw [char_sum]; split_ifs <;> positivity
  have origin:P 0=Fintype.card K:=by simp [P,pk,sign]
  have total:(∑ x,P x)=64:=by
    unfold P; rw [Finset.sum_comm]
    have each (y:K):(∑ x,D.pk y.val x)=if y=0 then 64 else 0:=by
      rw [D.plane_orthogonal hr]; by_cases nz:y=0
      · subst y; simp
      · have v:y.val≠(0:Word 6):=fun e=>nz (Subtype.ext e); rw [if_neg nz,if_neg v]
    simp only [each,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have gauss:(∑ x,D.pq x*P x)= -8*(Fintype.card K:ℤ):=by
    unfold P; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    have each (y:K):(∑ x,D.pq x*D.pk y.val x)= -8:=by
      rw [D.plane_gauss hk ev (Or.inr br)]; simp [br,pq,qs,sign]
    simp only [each,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
  have each (x:Word 6):2*(Fintype.card K:ℤ)*Marks.atom 0 x≤P x+D.pq x*P x:=by
    by_cases z:x=0
    · subst x; simp [origin,pq,qBase,halfBit,sign,Marks.atom]; omega
    · rw [Marks.atom,if_neg z,mul_zero]
      rcases Binary60.Low.bitCases (D.qBase x) with q|q <;> simp [pq,q,sign] <;> have t:=row x <;> omega
  have bound:=Finset.sum_le_sum (s:=Finset.univ) (fun x _=>each x)
  simp only [←Finset.mul_sum,atom_sum,mul_one,Finset.sum_add_distrib,total,gauss] at bound
  have cap:Fintype.card K≤6:=by omega
  rw [Module.card_eq_pow_finrank (K:=F)] at cap ⊢
  change 2^Module.finrank F K≤6 at cap; change 2^Module.finrank F K≤4
  have lt:Module.finrank F K<3:=by by_contra! n; have t:=Nat.pow_le_pow_right (by decide : 0<2) n; omega
  interval_cases Module.finrank F K <;> decide

 
theorem elliptic_almost_singular (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (K:Submodule F (Word 6)) (s:Word 6)
    (only:∀ y:K,D.qBase y.val=1 → y.val=s): Module.finrank F K≤2:=by
  by_contra! big
  have size:8≤Fintype.card K:=by rw [Module.card_eq_pow_finrank (K:=F)]; exact Nat.pow_le_pow_right (by decide : 0<2) big
  have zero (y:K):D.qBase y.val=0:=by
    apply (Binary60.Low.bitCases _).resolve_right; intro one
    let f:=D.qBase ∘ K.subtype.toAddMonoidHom
    have deg:degreeLE 2 f:=degree_precomp 2 K.subtype.toAddMonoidHom D.qBase (D.qBase_degree ev)
    have lower:=minimum_mass 2 f deg ⟨y,fun e=>one_ne_zero (one.symm.trans e)⟩
    have eq (z:K):((f z).val:ℕ)=if z=y then 1 else 0:=by
      by_cases h:z=y
      · subst z; rw [if_pos rfl]; exact congrArg ZMod.val one
      · have nil:D.qBase z.val=0:=(Binary60.Low.bitCases _).resolve_right (fun a=>h (Subtype.ext ((only z a).trans (only y one).symm)))
        rw [if_neg h]; exact congrArg ZMod.val nil
    have mass1:mass f=1:=by simp [mass,eq]
    rw [mass1] at lower; omega
  have cap:=D.elliptic_singular_size hk ev br hr K zero; omega

theorem excess_kernel_dim (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (hf:full C) (hi:Function.Injective (column C))
    (empty:nonsing C=∅) (h:ℕ) (m:D.nConst=2*h+1) (hs:D.markSum≠0) (mg:mass (D.auxG h)=28)
    (K:Submodule F (Word 6)) (ker:∀ y:K,D.multEval D.excess y.val=0):Module.finrank F K≤2:=by
  apply D.elliptic_almost_singular hk ev br hr K D.markSum
  exact fun y q=>((D.kernel_twenty_eight hk hd ev br hr hf hi empty h m hs mg y.val q).mp (ker y)).1
end Binary57.Chart
