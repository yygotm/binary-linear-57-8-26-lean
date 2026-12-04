import Binary57.NonzeroUnbalanced
import Binary57.FiveEvenGramModel
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary60.Low (supp)
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1550000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem thirteen_zero_spectrum (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (hf:full C) (m:D.nConst=13) (zero:D.markSum=0) :
    (∑ y,D.auxD y)=55 ∧ ∀ t:Word 6,t≠0 →
      D.multEval D.auxD t=24+4*((D.qBase t).val:ℤ)+8*D.planeMarkMass t := by
  have hs:D.signedMarks 6 0= -1:=by
    simp [signedMarks,D.no_origin_mark hr hf,eps,zero,atom]
  have q:=D.aux_ft hk ev br hr 6 m 0
  rw [hs] at q
  have total:(∑ y,D.auxD y)=55:=by
    simp [FT,pk,pq,qBase,halfBit,sign,rho] at q
    omega
  refine ⟨total,fun t nt=>?_⟩
  have h:=D.mult_eval_bits D.auxD t
  have e:D.signedMarks 6 t=D.planeMarkMass t:=by simp [signedMarks,zero,atom,nt]
  rw [total,D.aux_ft hk ev br hr 6 m t,e,if_neg nt] at h
  have q:2*((D.qBase t).val:ℤ)=1-D.pq t:=(by decide : ∀ t:F,2*(t.val:ℤ)=1-sign t) _
  norm_num [rho] at h
  omega

theorem thirteen_zero_moments (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (hf:full C) (hi:Function.Injective (column C))
    (empty:nonsing C=∅) (m:D.nConst=13) (zero:D.markSum=0) :
    (∑ y,(D.auxD y)^2)=75 ∧ (∑ y,chooseTwo (D.auxD y))=10 := by
  obtain ⟨total,law⟩:=D.thirteen_zero_spectrum hk ev br hr hf m zero
  have point (x:Word 6) (nx:x≠0):(D.multEval D.auxD x)^2=
      576+208*((D.qBase x).val:ℤ)+448*D.planeMarkMass x := by
    rw [law x nx]
    rcases Binary60.Low.bitCases (D.qBase x) with h|h
    · rw [h,ZMod.val_zero,D.mark_mass_indicator hi hr]
      split <;> decide
    · rw [D.mark_singular hk ev br hi hr empty x h,h,ZMod.val_one]
      decide
  have qs:(∑ x:Word 6,((D.qBase x).val:ℤ))=36:=by
    have t:=D.sign_plane hk ev (by omega : delta C≠128)
    rw [br] at t
    have a (x:Word 6):sign (D.qBase x)=1-2*((D.qBase x).val:ℤ):=(by decide : ∀ x:F,sign x=1-2*x.val) _
    simp only [a,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      show Fintype.card (Word 6)=64 by decide,nsmul_eq_mul,mul_one] at t
    omega
  let off:Finset (Word 6):=Finset.univ.erase 0
  have cut (f:Word 6→ℤ):(∑ p∈off,f p)+f 0=∑ p:Word 6,f p:=Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have e:=cut (fun p=>(D.multEval D.auxD p)^2)
  have h:=cut (fun p=>((D.qBase p).val:ℤ))
  have g:=cut D.planeMarkMass
  have all:=D.eval_moments hr D.auxD (by simp [auxD])
  rw [total] at all
  rw [all.2,show D.multEval D.auxD 0=0 by simp [multEval]] at e
  rw [qs,show D.qBase 0=0 by simp [qBase,halfBit],ZMod.val_zero] at h
  rw [D.mark_mass_total,D.no_origin_mark hr hf,m] at g
  have expr:=Finset.sum_congr (s₁:=off) rfl (fun p hp=>point p (Finset.mem_erase.mp hp).1)
  have n:off.card=63:=by simp [off,Finset.card_erase_of_mem,show Fintype.card (Word 6)=64 by decide]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,n] at expr
  have pow:(∑ y,(D.auxD y)^2)=75:=by norm_num at e h g expr; omega
  have cs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun y _=>two_bin (D.auxD y))
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,pow,total] at cs
  exact ⟨pow,by omega⟩

private theorem mass_of_rank (r:Fin 7) (m:ℤ) (lo:36≤m) (hi:m≤56)
    (w:2*m=64 ∨ 2*m=64-2^(6-r.val/2) ∨ 2*m=64+2^(6-r.val/2)):
    m=36 ∨ m=40 ∨ m=48 := by
  fin_cases r <;> norm_num at w <;> omega

theorem thirteen_zero_aux (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=13) (zero:D.markSum=0) :
    let g:=D.auxG 6
    (mass g=36 ∨ mass g=40) ∧
    (∑ y,D.excess y)=(56-(mass g:ℤ))/2 ∧
    (∀ y,D.excess y=0 ∨ D.excess y=1) ∧
    (∑ y∈supp g,D.excess y)=(mass g:ℤ)/4-9 := by
  dsimp only
  let b:=D.excess
  let g:=D.auxG 6
  have nn (y:Word 6):0≤b y:=by have a:=D.aux_nonnegative hd ev y; change 0≤D.auxD y/2; omega
  have np (y:Word 6):0≤b y*(b y-1):=by
    by_cases t:b y=0
    · simp [t]
    · exact mul_nonneg (nn y) (by have j:=nn y; omega)
  have bn:=Finset.sum_nonneg (s:=(Finset.univ:Finset (Word 6))) (fun y _=>nn y)
  have sn:=Finset.sum_nonneg (s:=(Finset.univ:Finset (Word 6))) (fun y _=>np y)
  have an:=Finset.sum_nonneg (s:=supp g) (fun y _=>nn y)
  obtain ⟨tot,eval⟩:=D.thirteen_zero_spectrum hk ev br hr hf m zero
  have pairs:=(D.thirteen_zero_moments hk ev br hr hf hi empty m zero).2
  obtain ⟨size,cost⟩:=D.aux_cost_formula hk ev br hr 6 m
  change 2*(∑ y,b y)=_ at size
  rw [tot,show ((g 0).val:ℤ)=1 by norm_num [g,auxG,aConst,qBase,halfBit,rho]; decide] at size
  change 2*((∑ y,b y*(b y-1))+(∑ y∈supp g,b y))=_ at cost
  rw [pairs] at cost
  change 2*(∑ y,b y)=56-(mass g:ℤ) at size
  change 2*((∑ y,b y*(b y-1))+(∑ y∈supp g,b y))=10-(∑ y,b y) at cost
  have w:=quadratic_weights (D.aux_quadratic ev 6)
  let r:=Module.finrank F (CodeArithmetic.polarMap (D.aux_quadratic ev 6)).range
  have ub:r≤6:=by
    have t:=Submodule.finrank_le (CodeArithmetic.polarMap (D.aux_quadratic ev 6)).range
    rwa [Module.finrank_fin_fun] at t
  change 2*(mass g:ℤ)=64 ∨ 2*(mass g:ℤ)=64-2^(6-r/2) ∨
    2*(mass g:ℤ)=64+2^(6-r/2) at w
  have candidates:mass g=36 ∨ mass g=40 ∨ mass g=48:=by
    have a:=mass_of_rank ⟨r,by omega⟩ (mass g:ℤ) (by omega) (by omega) w
    omega
  have not48:mass g≠48:=by
    intro high
    let p:=fun y=>1-g y
    have pd:degreeLE 2 p:=by
      have e:p=(fun y=>1+g y):=funext (fun y=>(by decide : ∀ t:F,1-t=1+t) (g y))
      rw [e]
      exact Binary60.Low.addDeg 2 (Binary60.Low.constDeg 2 (1:F)) (D.aux_quadratic ev 6)
    have pm:mass p=16:=by
      have t (y:Word 6):(p y).val+(g y).val=1:=(by decide : ∀ x:F,(1-x).val+x.val=1) _
      have s:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun y _=>t y)
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,show Fintype.card (Word 6)=64 by decide,nsmul_eq_mul,mul_one] at s
      change mass p+mass g=64 at s
      omega
    have ev0 (Y:Word 6→ℤ):D.multEval Y 0=0:=by
      simp only [multEval,map_zero,ZMod.val_zero,Nat.cast_zero,mul_zero,Finset.sum_const_zero]
    have div8 (x:Word 6):8∣D.multEval (fun y=>((g y).val:ℤ)) x:=by
      by_cases z:x=0
      · subst x; rw [ev0]; exact dvd_zero _
      have d:=cut16 p pd pm (D.quotientPair x)
      have c:=D.bit_ft hr x 0
      simp only [if_pos rfl,if_neg z] at c
      have u (y:Word 6):D.pk 0 y=1:=by rw [pk,map_zero,LinearMap.zero_apply]; decide
      simp only [u,mul_one] at c
      have h (y:Word 6):(((g y).val:ℤ)+(p y).val)=1:=
        (by decide : ∀ t:F,(t.val:ℤ)+(1-t).val=1) _
      have sum:=Finset.sum_congr (s₁:=Finset.univ) rfl
        (fun y _=>congrArg (fun i:ℤ=>i*(D.quotientPair x y).val) (h y))
      simp only [add_mul,Finset.sum_add_distrib,one_mul] at sum
      have v:(∑ y,((g y).val:ℤ)*(D.quotientPair x y).val)=D.multEval (fun y=>((g y).val:ℤ)) x:=by
        unfold multEval; apply Finset.sum_congr rfl; intro y _
        exact congrArg (fun q:F=>((g y).val:ℤ)*q.val) (dot_comm _ _)
      rw [v] at sum; omega
    have bs:(∑ y,b y)=4:=by omega
    have evl (x:Word 6):2∣D.multEval b x:=by
      by_cases z:x=0
      · subst x; rw [ev0]; exact dvd_zero _
      · have h:=eval x z
        rw [D.eval_decomposition hk ev br hr 6 m] at h
        have e:=div8 x
        change D.multEval (fun y=>((g y).val:ℤ)) x+2*D.multEval b x=
          24+4*((D.qBase x).val:ℤ)+8*D.planeMarkMass x at h
        omega
    have all:=D.many_zero_eval hr b nn (by simp [b,excess,auxD]) (Or.inr bs) evl
    obtain ⟨x,nx,wx⟩:∃ x:Word 6,x≠0 ∧ D.multEval b x=0:=by
      by_contra! none
      have z (x:Word 6):D.zeroEval b x=if x=0 then 1 else 0:=by
        by_cases xz:x=0
        · subst x; simp only [zeroEval,ev0,ite_true]
        · simp [zeroEval,xz,none x xz]
      simp only [z,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at all
      omega
    have rel (y:Word 6):D.qBase y=((D.multEval b y/2:ℤ):F):=by
      by_cases z:y=0
      · subst y; rw [ev0]; simp [qBase,halfBit]
      · have e:=eval y z
        rw [D.eval_decomposition hk ev br hr 6 m] at e
        change D.multEval (fun x=>((g x).val:ℤ)) y+2*D.multEval b y=
          24+4*((D.qBase y).val:ℤ)+8*D.planeMarkMass y at e
        have d:=div8 y
        have eq :(D.multEval b y/2)%2=((D.qBase y).val:ℤ)%2:=by omega
        rw [←ZMod.natCast_zmod_val (D.qBase y),←Int.cast_natCast]
        exact (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr eq.symm
    have change_x (y:Word 6):D.qBase (y+x)=D.qBase y:=by
      rw [rel (y+x),D.eval_period b nn x wx,←rel]
    have qx:D.qBase x=0:=by
      have t:=change_x 0
      rw [zero_add] at t
      simpa [qBase,halfBit] using t
    have ker:D.quotientPair x=0:=by
      apply LinearMap.ext; intro y
      change D.quotientPair x y=0
      have t:=change_x y
      rw [D.base_add_symm ev,qx,add_zero] at t
      exact (dot_comm _ _).trans (add_eq_left.mp t)
    exact nx (D.quotientPair_inj hr (ker.trans (map_zero _).symm))

  have mass2:mass g=36 ∨ mass g=40:=candidates.imp_right (fun b=>b.resolve_right not48)
  have bit (y:Word 6):b y=0 ∨ b y=1:=by
    by_contra! know
    have a:2≤b y:=by have l:=nn y; omega
    have n:=Finset.single_le_sum (s:=Finset.univ) (fun x _=>np x) (Finset.mem_univ y)
    have m:2≤b y*(b y-1):=by nlinarith [mul_nonneg (sub_nonneg.mpr a) (show 0≤b y-1 by omega)]
    rcases mass2 with m|m <;> rw [m] at size <;> omega
  have ub0:(∑ y,b y*(b y-1))=0:=by
    have p (y:Word 6):b y*(b y-1)=0:=by rcases bit y with a|a <;> rw [a] <;> decide
    simp [p]
  change (mass g=36 ∨ mass g=40) ∧ (∑ y,b y)=(56-(mass g:ℤ))/2 ∧
    (∀ y,b y=0 ∨ b y=1) ∧ (∑ y∈supp g,b y)=(mass g:ℤ)/4-9
  refine ⟨mass2,by omega,bit,?_⟩
  rw [ub0] at cost
  rcases mass2 with m|m <;> rw [m] at size ⊢ <;> omega
end Binary57.Chart
