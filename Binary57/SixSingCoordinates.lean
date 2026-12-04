import Binary57.SixSingCanonical
import Binary57.NineAux28Model

namespace Binary57.Chart.SixSingRankFive
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic ExcessEvaluation NineQuotient28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def canonicalForm (big:Bool) (x:Word 6):F:=
  qSixCanonical big (splitFourTwo x).1 (splitFourTwo x).2

def canonicalEval (x:Word 6):Word 6:=
  evalSixCanonical (splitFourTwo x).1 (splitFourTwo x).2

def canonicalHigh (x:Word 6):Prop:=4≤wt (canonicalEval x)
instance (x:Word 6):Decidable (canonicalHigh x):=by unfold canonicalHigh; infer_instance

def canonicalY (big:Bool) (x:Word 6):Prop:=canonicalForm big x=0 ∧ canonicalHigh x
instance (big:Bool) (x:Word 6):Decidable (canonicalY big x):=by unfold canonicalY; infer_instance

def canonicalZ (h:Fin 3) (s:Word 6):Finset (Word 6):=
  Finset.univ.filter (fun x=>
    (canonicalY (h==2) x ∧ x≠s)∨(h=1∧x=s))

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 6} (H:SixSingRankFive D T)

theorem canonical_coordinates (ev:∀ x:C,2∣wt x.val) (par:∀ x,2∣wt (T.eval x))
    (big:Bool) (frame:H.Fm=frameCanonical big):
    ∃ E:Word 6≃ₗ[F] Word 6,
      (∀ x,D.qBase (E x)=canonicalForm big x) ∧
      (∀ x,wt (T.eval (E x))=wt (canonicalEval x)):=by
  have er:encodeL.range=evenCuts:=by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x,rfl⟩
      exact encodeL_mem x
    · rw [even_cuts_dim,LinearMap.finrank_range_of_inj encodeL_inj,Module.finrank_fin_fun]
  let J:=LinearEquiv.ofInjective H.evalSection H.section_injective
  let R := (LinearEquiv.ofInjective encodeL encodeL_inj).trans
    ((LinearEquiv.ofEq _ _ (er.trans (H.section_range ev par).symm)).trans J.symm)
  have enc (x:Word 4):H.evalSection (R x)=encodeL x:=by
    change (J (J.symm ((LinearEquiv.ofEq _ _ (er.trans (H.section_range ev par).symm))
      (LinearEquiv.ofInjective encodeL encodeL_inj x)))).val=_
    rw [J.apply_symm_apply]
    rfl
  have qb (w:Word 4):ell4 (R w)=qCanonical big w:=by
    have mem:encodeL w∈H.Fm↔w≠0∧ell4 (R w)=0:=by
      rw [←enc]
      unfold Fm
      constructor
      · intro h
        obtain ⟨u,hu,e⟩:=Finset.mem_image.mp h
        have rel:=H.section_injective e
        obtain ⟨_,non,q⟩:=Finset.mem_filter.mp hu
        rw [rel] at non q
        exact ⟨fun t=>non (t ▸ R.map_zero),q⟩
      · rintro ⟨nw,zero⟩
        exact Finset.mem_image.mpr ⟨R w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,R.map_ne_zero_iff.mpr nw,zero⟩,rfl⟩
    rw [frame] at mem
    by_cases w0:w=0
    · rw [w0,R.map_zero,show ell4 0=0 by decide,qCanonical]
      simp only [true_or,ite_true]
    · rw [qCanonical,if_congr (show (w=0∨encodeL w∈frameCanonical big)↔ell4 (R w)=0 from
        (or_iff_right w0).trans (mem.trans (and_iff_right w0))) rfl rfl]
      rcases Binary60.Low.bitCases (ell4 (R w)) with e|e <;> simp only [e,ite_true,one_ne_zero,ite_false]
  let E:Word 6≃ₗ[F] Word 6:=splitFourTwo.trans (((LinearEquiv.refl F (Word 2)).prodCongr R).trans H.E)
  refine ⟨E,fun x=>?_,fun x=>?_⟩
  · let p:=splitFourTwo x
    change D.qBase (H.E (p.1,R p.2))=_
    rw [H.form,qb]
    rfl
  · let p:=splitFourTwo x
    change wt (T.eval (H.E (p.1,R p.2)))=_
    rw [←coordinate_permute_wt H.e,H.eval_chart,enc]
    rfl

private theorem high_card_arithmetic (h:Fin 3) (k:ℕ) (small:k<6)
    (law:(2*(5+h.val)+1:ℤ)+eps (5+h.val)=8+2*(k:ℤ)):
    k=(if h==2 then 4 else 2):=by
  have e : ∀ h:Fin 3,∀ k:Fin 6,(2*(5+h.val)+1:ℤ)+eps (5+h.val)=8+2*(k.val:ℤ)→
      k.val=(if h==2 then 4 else 2):=by decide +kernel
  exact e h ⟨k,small⟩ law

private theorem high_of_mass (p q:Prop) [Decidable p] [Decidable q] (z:ℤ)
    (bit:z=0∨z=1)
    (e:z+(if p then -1 else 1)=(if q then 1 else 0)):
    q↔¬p:=by
  by_cases a:p <;> by_cases b:q
  all_goals simp only [a,b,ite_true,ite_false] at e
  · omega
  · exact ⟨fun h=>False.elim (b h),fun n=>False.elim (n a)⟩
  · exact ⟨fun _=>a,fun _=>b⟩
  · omega

private theorem root_mass (P:Prop) [Decidable P] (z:ℤ)
    (e:z+(if P then -1 else 1)=(if ¬P then 1 else 0)):
    z=(if P then 1 else 0):=by
  by_cases h:P <;>
    simp only [h,not_true,not_false_eq_true,ite_true,ite_false] at e ⊢ <;>
    omega

include H in
theorem normalized_singular (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (h:Fin 3) (m:D.nConst=2*(5+h.val)+1) (ns:D.markSum≠0) (s:D.qBase D.markSum=0)
    (Q:Word 6→F) (par:∀ x,2∣wt (T.eval x))
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks (5+h.val) x):
    ∃ E:Word 6≃ₗ[F] Word 6,∃ p:Word 6,p≠0∧canonicalForm (h==2) p=0∧
      (canonicalHigh p↔h≠1) ∧
      (∀ x,D.qBase (E x)=canonicalForm (h==2) x) ∧
      (∀ x,D.planeMarkMass (E x)=if x∈canonicalZ h p then 1 else 0):=by
  let b:=h==2
  have full:=H.frame_has_full hk hd ev hf hi br hr empty (5+h.val) (by omega) (by omega) m ns s Q par law
  have num:=H.high_count hk hd ev hf hi br hr empty (5+h.val) (by omega) (by omega) m ns s Q par law
  have count:(H.Fm.filter (fun x=>4≤wt x)).card=(if b then 4 else 2):=by
    let k:ℕ:=(H.Fm.filter (fun x=>4≤wt x)).card
    have cap:k<6:=(Finset.card_filter_le _ _).trans_lt (H.frame_card ▸ (by decide : (5:ℕ)<6))
    change k=(if h==2 then 4 else 2)
    exact high_card_arithmetic h k cap num
  obtain ⟨J,j⟩:=H.choose_canonical hk ev br hr par b full count
  obtain ⟨E,q,v⟩:=J.canonical_coordinates ev par b j
  let p:=E.symm D.markSum
  have ep:E p=D.markSum:=E.apply_symm_apply _
  have p0:p≠0:=fun e=>ns (ep.symm.trans (e ▸ E.map_zero))
  have qp:canonicalForm b p=0:=(q p).symm.trans ((congrArg D.qBase ep).trans s)
  have sel (x:Word 6):D.signedMarks (5+h.val) (E x)=if canonicalY b x then 1 else 0:=by
    rw [J.selected hk hd ev hf hi br hr empty (5+h.val) (by omega) (by omega) m ns s Q par law (E x),q,v]
    rfl
  have atOrigin:D.signedMarks (5+h.val) (E p)=
      D.planeMarkMass D.markSum+eps (5+h.val):=by rw [ep,signedMarks,atom,if_pos rfl,mul_one]
  have ee : eps (5+h.val)=if h=1 then -1 else 1:=
    (by decide : ∀ h:Fin 3,eps (5+h.val)=if h=1 then -1 else 1) h
  have both:canonicalHigh p↔h≠1:=by
    have v:=sel p
    have cv:canonicalY b p↔canonicalHigh p:=⟨And.right,fun h=>⟨qp,h⟩⟩
    rw [atOrigin,if_congr cv rfl rfl,ee] at v
    exact high_of_mass (h=1) (canonicalHigh p) _ (D.mark_mass_is_bit hi hr D.markSum) v
  refine ⟨E,p,p0,qp,both,q,fun x=>?_⟩
  have a:=sel x
  have en:E x=D.markSum↔x=p:=⟨fun e=>E.injective (e.trans ep.symm),fun e=>(congrArg E e).trans ep⟩
  rw [signedMarks,atom,if_congr en rfl rfl] at a
  have incl:x∈canonicalZ h p↔(canonicalY b x∧x≠p)∨h=1∧x=p:=by
    simp only [canonicalZ,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  rw [if_congr incl rfl rfl]
  by_cases e:x=p
  · subst x
    rw [if_pos rfl,mul_one] at a
    have eps : eps (5+h.val)=if h=1 then -1 else 1:=(by decide : ∀ h:Fin 3,eps (5+h.val)=if h=1 then -1 else 1) h
    have cp : canonicalY b p ↔ h≠1:=⟨fun z=>both.mp z.2,fun z=>⟨qp,both.mpr z⟩⟩
    rw [eps,if_congr cp rfl rfl] at a
    have eq:=root_mass (h=1) _ a
    simpa only [ne_eq,not_true_eq_false,false_and,and_false,false_or,and_true] using eq
  · rw [if_neg e,mul_zero,add_zero] at a
    simpa only [e,ne_eq,not_false_eq_true,and_true,and_false,or_false] using a

end Binary57.Chart.SixSingRankFive
