import Binary57.SixAuxSingularSection
import Binary57.AxesFrame
namespace Binary57.Chart.SixSingRankFive
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic ExcessEvaluation NineQuotient28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 6} (H:SixSingRankFive D T)

include H in
theorem selected (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (h:ℕ) (lo:5≤h) (up:h≤7) (m:D.nConst=2*h+1) (ns:D.markSum≠0)
    (s:D.qBase D.markSum=0) (Q:Word 6→F)
    (par:∀ x,2∣wt (T.eval x))
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x)
    (x:Word 6):
    D.signedMarks h x=if D.qBase x=0 ∧ 4≤wt (T.eval x) then 1 else 0 :=by
  have b:=D.signed_marks_bit hk hd ev hf hi br hr empty h (by omega) up m ns s
  rw [D.auxiliary28_selected T Q (by decide) hr hf h ns law b]
  change (if wt (T.eval x)=6∨wt (T.eval x)=4 ∧ D.qBase x=0 then 1 else 0)=_
  have cap:wt (T.eval x)≤6:=(Finset.card_filter_le _ _).trans (by decide)
  have wt6 (t:wt (T.eval x)=6):D.qBase x=0:=by
    apply (Binary60.Low.bitCases _).resolve_right
    intro q
    have w:D.signedMarks h x=1:=by
      rw [D.auxiliary28_selected T Q (by decide) hr hf h ns law b,if_pos (Or.inl t)]
    have ne:x≠D.markSum:=fun e=>zero_ne_one (s.symm.trans ((congrArg D.qBase e).symm.trans q))
    rw [signedMarks,D.mark_singular hk ev br hi hr empty _ q,atom,if_neg ne,mul_zero,add_zero] at w
    exact zero_ne_one w
  have even:2∣wt (T.eval x):=par x
  apply if_congr _ rfl rfl
  constructor
  · rintro (t|⟨w,q⟩)
    · exact ⟨wt6 t,by omega⟩
    · exact ⟨q,by omega⟩
  · rintro ⟨q,w⟩
    rcases (show wt (T.eval x)=4∨wt (T.eval x)=6 by omega) with a|a
    · exact Or.inr ⟨a,q⟩
    · exact Or.inl a

noncomputable def Fm : Finset (Word 6):=ellipticFrame.image H.evalSection

theorem frame_card : H.Fm.card=5:=
  (Finset.card_image_of_injective _ H.section_injective).trans elliptic_frame_card

theorem frame_sum : ∑ w∈H.Fm,w=0:=by
  rw [Fm,Finset.sum_image H.section_injective.injOn,←map_sum,elliptic_frame_sum,map_zero]

theorem frame_no0 : 0∉H.Fm:=by
  intro h
  obtain ⟨w,hw,e⟩:=Finset.mem_image.mp h
  exact (Finset.mem_filter.mp hw).2.1 (H.section_injective (e.trans H.evalSection.map_zero.symm))

theorem frame_avoids : ∀ x∈H.Fm,∀ y∈H.Fm,x≠y→x+y∉H.Fm:=by
  rintro x hx y hy ne hsum
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
  obtain ⟨c,hc,eq⟩:=Finset.mem_image.mp hsum
  rw [←map_add] at eq
  have r:=H.section_injective eq
  subst c
  have rel : ∀ a b:Word 4,a≠0→ell4 a=0→b≠0→ell4 b=0→a≠b→
      ¬(a+b≠0 ∧ ell4 (a+b)=0):=by decide +kernel
  exact rel a b (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp ha).2.2
    (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp hb).2.2
    (fun e=>ne (congrArg H.evalSection e)) (Finset.mem_filter.mp hc).2

theorem frame_cuts (ev:∀ x:C,2∣wt x.val) (par:∀ x,2∣wt (T.eval x)):
    ∀ x∈H.Fm,x∈evenCuts:=by
  intro x hx
  obtain ⟨w,_,rfl⟩:=Finset.mem_image.mp hx
  rw [←H.section_range ev par]
  exact ⟨w,rfl⟩

theorem frame_has_full (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (h:ℕ) (lo:5≤h) (up:h≤7) (m:D.nConst=2*h+1) (ns:D.markSum≠0) (s:D.qBase D.markSum=0)
    (Q:Word 6→F) (par:∀ x,2∣wt (T.eval x))
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x):
    (1:Word 6)∈H.Fm:=by
  have full:(1:Word 6)∈evenCuts:=by
    unfold evenCuts
    rw [LinearMap.mem_ker]
    decide
  rw [←H.section_range ev par] at full
  obtain ⟨w,we⟩:=full
  have wn:w≠0:=fun z=>by rw [z,map_zero] at we; exact (by decide : (0:Word 6)≠1) we
  have x:T.eval (H.E (0,w))=1:=by
    let P:=Binary57.Cost.permute H.e
    apply P.injective
    have pi:P (1:Word 6)=1:=rfl
    change H.evalSection w=P 1
    rw [we,pi]
  have f:D.qBase (H.E (0,w))=0:=by
    apply (Binary60.Low.bitCases _).resolve_right
    intro no
    have wt:wt (T.eval (H.E (0,w)))=6:=by rw [x]; decide
    have b:=D.signed_marks_bit hk hd ev hf hi br hr empty h (by omega) up m ns s
    have m0:D.signedMarks h (H.E (0,w))=1:=by
      rw [D.auxiliary28_selected T Q (by decide) hr hf h ns law b,if_pos (Or.inl wt)]
    have ne:H.E (0,w)≠D.markSum:=fun e=>zero_ne_one (s.symm.trans ((congrArg D.qBase e).symm.trans no))
    rw [signedMarks,D.mark_singular hk ev br hi hr empty _ no,atom,if_neg ne,mul_zero,add_zero] at m0
    exact zero_ne_one m0
  rw [H.form,show hyper 0=0 by decide,zero_add] at f
  exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,wn,f⟩,we⟩

end Binary57.Chart.SixSingRankFive
