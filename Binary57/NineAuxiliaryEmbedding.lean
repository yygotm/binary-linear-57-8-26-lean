import Binary57.SixAuxEvaluation
import Binary57.EightAuxEvaluation
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem nine_aux_twenty_eight (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (hf:full C) (hi:Function.Injective (column C))
    (empty:nonsing C=∅) (m:D.nConst=9) (s:D.markSum≠0) (w:mass (D.auxG 4)=28) :
    ∃ (T:ExcessEvaluation D 5) (Q:Word 6→F),
      (∀ x,2∣wt (T.eval x)) ∧
      (∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 4 x) ∧
      Module.finrank F T.eval.range=4 ∧ Module.finrank F T.eval.ker=2 := by
  obtain ⟨n,bit,_⟩:=D.excess_support_profile hk hd ev br hr hf hi empty 4 (by decide) (by decide) m s (Or.inr w)
  rw [if_pos rfl,w] at n
  obtain ⟨T⟩:=ExcessEvaluation.exists_of_bits D 5 bit (n.trans (by decide))
  obtain ⟨Q,_,loc⟩:=D.eval_aux_twenty_eight hk ev hf br hr 4 m s w
  have e (x:Word 6) (h:x≠0):(wt (T.eval x):ℤ)=
      2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 4 x:=(T.eval_weight x).trans (loc x h)
  have even (x:Word 6):2∣wt (T.eval x):=by
    by_cases he:x=0
    · simp [he,wt]
    · have t:=e x he; omega
  have dim:=D.excess_kernel_dim hk hd ev br hr hf hi empty 4 m s w T.eval.ker
    (fun x=>by rw [←T.eval_weight,LinearMap.mem_ker.mp x.property,show wt (0:Word 5)=0 by decide]; rfl)
  have sum:=T.eval.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at sum
  have cap : T.eval.range≠⊤:=by
    intro h
    obtain ⟨y,t⟩:=LinearMap.range_eq_top.mp h (Pi.single (0:Fin 5) 1)
    have er:=even y
    rw [t,show wt (Pi.single (0:Fin 5) (1:F))=1 by decide] at er
    omega
  have r:=Submodule.finrank_lt cap
  rw [Module.finrank_fin_fun] at r
  exact ⟨T,Q,even,e,by omega,by omega⟩

theorem nine_aux_twenty_four (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (hf:full C) (hi:Function.Injective (column C))
    (empty:nonsing C=∅) (m:D.nConst=9) (s:D.markSum≠0) (w:mass (D.auxG 4)=24) :
    ∃ (T:ExcessEvaluation D 7) (L:Submodule F (Word 6)) (Q:L→F),
      Module.finrank F L=4 ∧ degreeLE 2 Q ∧ Q 0=0 ∧ (∑ u:L,sign (Q u))=4 ∧
      D.qBase D.markSum=1 ∧ (∀ i,D.auxG 4 (T.point i)=0) ∧ (∀ x,2∣wt (T.eval x)) ∧
      (∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
        2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks 4 p.val) ∧
      (∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks 4 p) ∧
      (∀ p,((wt (T.eval p)/2:ℕ):F)=D.qBase p+(if p∈L then 0 else 1)) ∧
      (∀ p,T.eval p=0→p=0 ∨ (p=D.markSum ∧ p∉L)) ∧
      Module.finrank F T.eval.ker≤1 := by
  obtain ⟨n,bit,cond⟩:=D.excess_support_profile hk hd ev br hr hf hi empty 4 (by decide) (by decide) m s (Or.inl w)
  have prof:=cond w
  rw [if_pos rfl,w] at n
  obtain ⟨T⟩:=ExcessEvaluation.exists_of_bits D 7 bit (n.trans (by decide))
  obtain ⟨L,Q,r,deg,q0,g,inL,outL⟩:=D.eight_aux_spectrum hk ev br hr hf 4 m s w
  have g0:D.auxG 4 0=0:=by norm_num [auxG,aConst,qBase,halfBit,rho]; decide
  rw [g0,show sign (0:F)=1 by decide,mul_one] at g
  have U (p:L) (np:p.val≠0):(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks 4 p.val:=(T.eval_weight _).trans (inL p np)
  have V (p:Word 6) (np:p∉L):(wt (T.eval p):ℤ)=
      2+2*((D.qBase p).val:ℤ)+4*D.signedMarks 4 p:=(T.eval_weight _).trans (outL p np)
  have even (p:Word 6):2∣wt (T.eval p):=by
    by_cases z:p=0
    · simp [z,wt]
    · by_cases l:p∈L
      · have t:=U ⟨p,l⟩ z; change (wt (T.eval p):ℤ)=_ at t; omega
      · have t:=V p l; omega
  have pairPar (p:Word 6):((wt (T.eval p)/2:ℕ):F)=D.qBase p+(if p∈L then 0 else 1):=by
    by_cases z:p=0
    · subst p; rw [if_pos L.zero_mem,map_zero,show D.qBase 0=0 by simp [qBase,halfBit]]
      decide
    · have e: (wt (T.eval p)/2:ℕ)%2 = ((D.qBase p).val+(if p∈L then 0 else 1))%2:=by
        by_cases l:p∈L
        · have t:=U ⟨p,l⟩ z
          change (wt (T.eval p):ℤ)=2*((D.qBase p).val:ℤ)+4*(Q ⟨p,l⟩).val+4*D.signedMarks 4 p at t
          rw [if_pos l,add_zero]
          omega
        · have t:=V _ l; rw [if_neg l]; omega
      have t:=congrArg (fun k:ℕ=>(k:F)) e
      rw [ZMod.natCast_mod,ZMod.natCast_mod,Nat.cast_add,ZMod.natCast_zmod_val] at t
      by_cases pl:p∈L <;> simpa only [pl,ite_true,ite_false,Nat.cast_zero,Nat.cast_one] using t
  have isolated (p:Word 6) (e:T.eval p=0):p=0 ∨ (p=D.markSum ∧ p∉L):=by
    by_cases l:p∈L
    · exact Or.inl (D.no_kernel_inside ev hr T.eval L pairPar p e l)
    · right
      refine ⟨?_,l⟩
      by_contra j
      have t:=V p l
      rw [e,show wt (0:Word 7)=0 by decide,Nat.cast_zero,signedMarks,atom,if_neg j,mul_zero,add_zero] at t
      have nn:0≤D.planeMarkMass p:=Finset.sum_nonneg (fun x _=>by unfold atom; split <;> omega)
      omega
  have size: Fintype.card T.eval.ker≤2:=by
    let f (x:T.eval.ker):F:=if x.val=0 then 0 else 1
    apply Fintype.card_le_of_injective f
    intro x y e
    rcases isolated _ (LinearMap.mem_ker.mp x.property) with x0|xs <;>
      rcases isolated _ (LinearMap.mem_ker.mp y.property) with y0|ys
    · exact Subtype.ext (x0.trans y0.symm)
    · exact (zero_ne_one (by simpa only [f,x0,ys.1,s,ite_false,ite_true,eq_self] using e)).elim
    · exact (one_ne_zero (by simpa only [f,y0,xs.1,s,ite_false,ite_true,eq_self] using e)).elim
    · exact Subtype.ext (xs.1.trans ys.1.symm)
  have dim:Module.finrank F T.eval.ker≤1:=by
    rw [Module.card_eq_pow_finrank (K:=F),show Fintype.card F=2 by decide] at size
    by_contra! too
    have p:2^2≤2^Module.finrank F T.eval.ker:=Nat.pow_le_pow_right (by decide) too
    omega
  refine ⟨T,L,Q,r,deg,q0,g,prof.1,fun i=>?_,even,U,V,pairPar,isolated,dim⟩
  apply (Binary60.Low.bitCases _).resolve_right
  intro v
  have pp:T.point i∈Binary60.Low.supp (D.auxG 4):=Binary60.Low.mem_supp.mpr (v ▸ one_ne_zero)
  have a:=Finset.single_le_sum (f:=D.excess) (s:=Binary60.Low.supp (D.auxG 4))
    (fun x _=>by rcases bit x with e|e <;> rw [e] <;> decide) pp
  rw [T.complete,if_pos (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),prof.2] at a
  omega

end Binary57.Chart
