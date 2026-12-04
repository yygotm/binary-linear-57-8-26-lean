import Binary57.SixAuxDual
import Binary57.Aux28SingularMarks
import Binary57.SixAuxBlockChart
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2250000

variable {C:BinaryCode 57} (D:Chart C 6 2)

def firstPair : Word 6 := ![1,1,0,0,0,0]
def referenceSix : Word 6 := unit 6 0+unit 6 2

structure SixSingRankFive (T:ExcessEvaluation D 6) where
  z:Word 6
  zn:z≠0
  ker:∀ x,x∈T.eval.ker↔x=0∨x=z
  e:Equiv.Perm (Fin 6)
  reference:Word 6
  refLaw:Binary57.Cost.permute e (T.eval reference)=referenceSix
  pairLaw:∀ x,D.quotientPair z x=dot (Binary57.Cost.permute e (T.eval x)) firstPair
  E:(Word 2×Word 4)≃ₗ[F] Word 6
  Ez:E (unit 2 0,0)=z
  Er:E (unit 2 1,0)=reference
  form:∀ r w,D.qBase (E (r,w))=hyper r+ell4 w

theorem six_aux_singular_kernel_rank_five (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (h:ℕ) (lo:5≤h) (up:h≤7) (m:D.nConst=2*h+1) (ns:D.markSum≠0)
    (s:D.qBase D.markSum=0) (T:ExcessEvaluation D 6) (Q:Word 6→F)
    (par:∀ x,2∣wt (T.eval x)) (dim:Module.finrank F T.eval.range=5)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x):
    Nonempty (SixSingRankFive D T) :=by
  obtain ⟨z,zn,ker⟩:=D.six_eval_kernel T dim
  have kz:z∈T.eval.ker:=(ker z).mpr (Or.inr rfl)
  have z0:D.qBase z=0:=by
    rcases D.aux28_kernel_sign T Q hk ev br hi hr empty law ⟨z,kz⟩ zn with a|a
    · exact a
    · exact (congrArg D.qBase a.1).trans s
  have bits:=D.signed_marks_bit hk hd ev hf hi br hr empty h (by omega) up m ns s
  have zero (x:Word 6) (e:T.eval x=1):D.qBase x=0:=by
    apply (Binary60.Low.bitCases _).resolve_right
    intro one
    have t:D.signedMarks h x=1:=by
      rw [D.auxiliary28_selected T Q (by decide) hr hf h ns law bits,e]
      rw [if_pos (Or.inl (by decide : wt (1:Word 6)=6))]
    have ne:x≠D.markSum:=fun z=>zero_ne_one (s.symm.trans (z ▸ one))
    rw [signedMarks,D.mark_singular hk ev br hi hr empty _ one,atom,if_neg ne,mul_zero,add_zero] at t
    exact zero_ne_one t
  have range:=D.six_eval_range T dim par
  have w:(1:Word 6)∈T.eval.range:=by rw [range,mem_evenSix]; decide
  obtain ⟨u,ue⟩:=w
  have eq:D.quotientPair z u=0:=by
    have qu:=zero u ue
    have r:=D.base_add ev u z
    rw [zero (u+z) (by rw [map_add,ue,LinearMap.mem_ker.mp kz,add_zero]),
      qu,z0,zero_add,zero_add] at r
    exact r.symm
  obtain ⟨a,ca⟩:=D.evaluation_check T ev z ker
  have evA:dot (1:Word 6) a=0:=by rw [←ue,←ca,eq]
  have bP:D.quotientPair z≠0:=fun x=>zn (D.quotientPair_inj hr (x.trans (map_zero _).symm))
  have not:a≠0:=by
    intro p
    apply bP
    apply LinearMap.ext
    intro x
    rw [ca,p,LinearMap.zero_apply]
    simp [dot]
  have not1:a≠1:=by
    intro p
    apply bP
    apply LinearMap.ext
    intro x
    rw [ca,p,LinearMap.zero_apply]
    exact (mem_evenSix _).mpr (par x)
  obtain ⟨b,bwt,bval⟩:=D.short_even_check T a par evA not not1
  obtain ⟨e,ee⟩:=ExcessEvaluation.equal_weight_permutation b firstPair (bwt.trans (by decide))
  let P:=Binary57.Cost.permute e
  have ep (x:Word 6):D.quotientPair z x=dot (P (T.eval x)) firstPair:=by
    have e':P b=firstPair:=ee
    rw [←e',ExcessEvaluation.coordinate_permute_dot,bval,ca]
  have v:P.symm referenceSix∈T.eval.range:=by
    rw [range,mem_evenSix]
    have a:=ExcessEvaluation.coordinate_permute_wt e (P.symm referenceSix)
    change wt (P (P.symm referenceSix))=_ at a
    rw [P.apply_symm_apply,show wt referenceSix=2 by decide] at a
    exact a ▸ (by decide : 2∣2)
  obtain ⟨r,r0⟩:=v
  have rE:P (T.eval r)=referenceSix:=by rw [r0,P.apply_symm_apply]
  have p:D.quotientPair z r=1:=by rw [ep,rE]; decide
  let r':=if D.qBase r=0 then r else r+z
  have qr:D.qBase r'=0:=by
    by_cases e:D.qBase r=0
    · rwa [show r'=r from if_pos e]
    · have qr:D.qBase r=1:=(Binary60.Low.bitCases _).resolve_left e
      rw [show r'=r+z from if_neg e,D.base_add ev,qr,z0,p,add_zero,CharTwo.add_self_eq_zero]
  have vR:P (T.eval r')=referenceSix:=by
    unfold r'
    split_ifs with e
    · exact rE
    · rw [map_add,LinearMap.mem_ker.mp kz,add_zero,rE]
  have pR:D.quotientPair z r'=1:=by rw [ep,vR]; decide
  obtain ⟨E,E0,E1,q⟩:=D.hyperbolic_split4 hk ev br hr z r' z0 qr pR
  exact ⟨⟨z,zn,ker,e,r',vR,ep,E,E0,E1,q⟩⟩

end Binary57.Chart
