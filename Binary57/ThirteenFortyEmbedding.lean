import Binary57.AuxiliaryEvenKernel
import Binary57.ExcessEvaluation
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary60.Low (supp addDeg constDeg)
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1750000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem thirteen_forty_embedding (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=13) (zero:D.markSum=0) (w:mass (D.auxG 6)=40) :
    ∃ (T:ExcessEvaluation D 8) (L:Submodule F (Word 6)) (Q:L→F),
      Module.finrank F L=4 ∧ degreeLE 2 Q ∧ Q 0=0 ∧ (∑ u:L,sign (Q u))=4 ∧
      Function.Injective T.eval ∧ (∀ x,2∣wt (T.eval x)) ∧
      (∃ j:Fin 8,∀ i:Fin 8,D.auxG 6 (T.point i)=if i=j then 1 else 0) ∧
      (∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=4-4*(Q p).val+
        2*((D.qBase p.val).val:ℤ)+4*D.planeMarkMass p.val) ∧
      (∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.planeMarkMass p) ∧
      (∀ p,((wt (T.eval p)/2:ℕ):F)=D.qBase p+(if p∈L then 0 else 1)) := by
  let g:=D.auxG 6
  let f (x:Word 6):F:=1+g x
  have g0:g 0=1:=by simp [g,auxG,aConst,qBase,halfBit,rho]; decide
  have f0:f 0=0:=by simp only [f,g0]; decide
  have fd:degreeLE 2 f:=addDeg 2 (constDeg 2 1) (D.aux_quadratic ev 6)
  have fm:mass f=24:=by
    have pt (x:Word 6):(f x).val+(g x).val=1:=(by decide : ∀ b:F,(1+b).val+b.val=1) _
    have v:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>pt x)
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
      show Fintype.card (Word 6)=64 by decide,mul_one] at v
    change mass f+mass g=64 at v
    change mass g=40 at w
    omega
  obtain ⟨L,Q,dim,q0,deg,gauss,inL,outL⟩:=D.eval_aux_twenty_four hr f fd fm
  rw [f0,show sign (0:F)=1 by decide,mul_one] at gauss
  have c:=D.thirteen_zero_aux hk hd ev hf hi br hr empty m zero
  dsimp only at c
  rw [w] at c
  obtain ⟨T⟩:=ExcessEvaluation.exists_of_bits D 8 c.2.2.1 (c.2.1.trans (by decide))
  have sum_in:(∑ i:Fin 8,((g (T.point i)).val:ℤ))=1:=by
    have h:=c.2.2.2
    change (∑ y∈supp g,D.excess y)=1 at h
    have kth (y:Word 6):D.excess y*((g y).val:ℤ)=if y∈supp g then D.excess y else 0:=by
      rcases Binary60.Low.bitCases (g y) with r|r
      · have b:y∉supp g:=by rw [Binary60.Low.mem_supp,r]; exact not_not_intro rfl
        simp only [r,b,ite_true,ite_false,ZMod.val_zero,ZMod.val_one,Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,mul_one]
      · have b:y∈supp g:=by rw [Binary60.Low.mem_supp,r]; decide
        simp only [r,b,ite_true,ite_false,ZMod.val_zero,ZMod.val_one,Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,mul_one]
    have a:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun y _=>kth y)
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,h] at a
    rw [Finset.sum_congr rfl (fun x _=>congrArg (fun e:ℤ=>e*((g x).val:ℤ)) (T.complete x))] at a
    simp only [ite_mul,one_mul,zero_mul,←Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,Finset.sum_image T.inj.injOn] at a
    exact a
  have labels:∃ j:Fin 8,∀ i:Fin 8,g (T.point i)=if i=j then 1 else 0:=by
    let X:=Finset.univ.filter (fun i:Fin 8=>g (T.point i)=1)
    have row (i:Fin 8):((g (T.point i)).val:ℤ)=if i∈X then 1 else 0:=by
      rcases Binary60.Low.bitCases (g (T.point i)) with e|e
      · simp only [e,ZMod.val_zero,Nat.cast_zero,X,Finset.mem_filter,zero_ne_one,and_false,ite_false]
      · simp only [e,ZMod.val_one,Nat.cast_one,X,Finset.mem_filter,Finset.mem_univ,eq_self,ite_true,and_true]
    simp only [row,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_const,nsmul_eq_mul,mul_one] at sum_in
    obtain ⟨j,jx⟩:=Finset.card_eq_one.mp (show X.card=1 by omega)
    refine ⟨j,fun i=>?_⟩
    by_cases ei:i=j
    · have a:i∈X:=by rw [jx,Finset.mem_singleton]; exact ei
      exact (Finset.mem_filter.mp a).2.trans (if_pos ei).symm
    · rw [if_neg ei]
      exact (Binary60.Low.bitCases _).resolve_right (fun a=>ei (Finset.mem_singleton.mp
        (jx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)))
  have evaluate (p:Word 6) (np:p≠0):
      2*(wt (T.eval p):ℤ)=D.multEval (fun y=>((f y).val:ℤ)) p-8+
        4*((D.qBase p).val:ℤ)+8*D.planeMarkMass p:=by
    have z: D.multEval (fun y=>((f y).val:ℤ)) p+D.multEval (fun y=>((g y).val:ℤ)) p=32:=by
      unfold multEval
      rw [←Finset.sum_add_distrib]
      have rr (y:Word 6):((f y).val:ℤ)*(D.quotientPair y p).val+
          ((g y).val:ℤ)*(D.quotientPair y p).val=((D.quotientPair p y).val:ℤ):=by
        rw [←add_mul]
        have tt:((f y).val:ℤ)+(g y).val=1:=(by decide : ∀ b:F,((1+b).val:ℤ)+b.val=1) _
        rw [tt,one_mul]
        exact congrArg (fun a:F=>(a.val:ℤ)) (dot_comm _ _)
      simp only [rr]
      have s:=D.plane_orthogonal hr p
      rw [if_neg np] at s
      have chi (y:Word 6):D.pk p y=1-2*((D.quotientPair p y).val:ℤ):=
        (by decide : ∀ b:F,sign b=1-2*(b.val:ℤ)) _
      simp only [chi,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
        Finset.card_univ,show Fintype.card (Word 6)=64 by decide,mul_one] at s
      omega
    have h:=(D.thirteen_zero_spectrum hk ev br hr hf m zero).2 p np
    rw [D.eval_decomposition hk ev br hr 6 m,←T.eval_weight] at h
    change D.multEval (fun y=>((g y).val:ℤ)) p+2*(wt (T.eval p):ℤ)=
      24+4*((D.qBase p).val:ℤ)+8*D.planeMarkMass p at h
    omega
  have iL (p:L) (np:p.val≠0):(wt (T.eval p.val):ℤ)=
      4-4*(Q p).val+2*((D.qBase p.val).val:ℤ)+4*D.planeMarkMass p.val:=by
    have h:=evaluate p.val np
    rw [inL p np] at h
    omega
  have oL (p:Word 6) (np:p∉L):(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.planeMarkMass p:=by
    have h:=evaluate p (fun h=>np (h ▸ L.zero_mem))
    rw [outL p np] at h
    omega
  have par (p:Word 6):((wt (T.eval p)/2:ℕ):F)=D.qBase p+(if p∈L then 0 else 1):=by
    by_cases z:p=0
    · subst p; rw [if_pos L.zero_mem,map_zero,show D.qBase 0=0 by simp [qBase,halfBit]]; decide
    · have e: (wt (T.eval p)/2:ℕ)%2=((D.qBase p).val+(if p∈L then 0 else 1))%2:=by
        by_cases pl:p∈L
        · have t:=iL ⟨p,pl⟩ z
          change (wt (T.eval p):ℤ)=4-4*(Q ⟨p,pl⟩).val+2*((D.qBase p).val:ℤ)+4*D.planeMarkMass p at t
          rw [if_pos pl,add_zero]
          omega
        · have t:=oL p pl
          rw [if_neg pl]
          omega
      have t:=congrArg (fun k:ℕ=>(k:F)) e
      rw [ZMod.natCast_mod,ZMod.natCast_mod,Nat.cast_add,ZMod.natCast_zmod_val] at t
      by_cases pl:p∈L <;> simpa only [pl,ite_true,ite_false,Nat.cast_zero,Nat.cast_one] using t
  have inj:Function.Injective T.eval:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x h
    by_cases pl:x∈L
    · exact D.no_kernel_inside ev hr T.eval L par x h pl
    · have t:=oL x pl
      rw [h,show wt (0:Word 8)=0 by decide,Nat.cast_zero] at t
      have a:0≤D.planeMarkMass x:=Finset.sum_nonneg (fun u _=>by unfold atom; split <;> omega)
      omega
  refine ⟨T,L,Q,dim,deg,q0,gauss,inj,fun p=>?_,labels,iL,oL,par⟩
  by_cases z:p=0
  · simp [z,wt]
  · by_cases pl:p∈L
    · have t:=iL ⟨p,pl⟩ z
      change (wt (T.eval p):ℤ)=4-4*(Q ⟨p,pl⟩).val+2*((D.qBase p).val:ℤ)+4*D.planeMarkMass p at t
      omega
    · have t:=oL p pl; omega
end Binary57.Chart
