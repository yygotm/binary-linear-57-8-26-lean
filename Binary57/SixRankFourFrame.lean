import Binary57.SixRankFourNonsingular
import Binary57.SixAuxWittChart
import Binary57.AxesFrame
namespace Binary57.Chart.SixRankFourNonsing
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates
open NineQuotient28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2450000

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 6} (H:SixRankFourNonsing D T)

theorem marks_by_grid (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (ns:D.markSum≠0) (Q:Word 6→F) (par:∀ x,2∣wt (T.eval x))
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 6 x)
    (p:Word 2) (w:Word 4):
    D.planeMarkMass (H.E (p,w))=if grid (H.Q w) ∧ hyper p+ell4 w=0 then 1 else 0:=by
  let x:=H.E (p,w)
  have eq:wt (T.eval x)=wt (ExcessEvaluation.block33 (H.Q w)):=H.site p w
  have six:wt (T.eval x)≠6:=fun k=>missing_six_grid _ (eq.symm.trans k)
  have cond:wt (T.eval x)=4 ↔ grid (H.Q w):=by rw [eq,high_grid]
  change D.planeMarkMass x=_
  by_cases z:x=0
  · have r:((p,w):Word 2×Word 4)=0:=H.E.map_eq_zero_iff.mp z
    have w0:w=0:=congrArg Prod.snd r
    rw [z,D.no_origin_mark hr hf,w0,map_zero]
    simp [grid]
  by_cases s:x=D.markSum
  · have e:((p,w):Word 2×Word 4)=(1,0):=H.E.injective (s.trans H.atS.symm)
    have q:D.qBase x=1:=(H.form p w).trans (by rw [show p=1 from congrArg Prod.fst e,show w=0 from congrArg Prod.snd e]; decide)
    rw [D.mark_singular hk ev br hi hr empty _ q]
    rw [show w=0 from congrArg Prod.snd e,map_zero]
    simp [grid]
  have mark:D.signedMarks 6 x=D.planeMarkMass x:=by rw [signedMarks,atom,if_neg s,mul_zero,add_zero]
  rcases Binary60.Low.bitCases (D.qBase x) with q|q
  · have wtCases:wt (T.eval x)=0 ∨ wt (T.eval x)=2 ∨ wt (T.eval x)=4:=by
      have ca:wt (T.eval x)≤6:=(Finset.card_filter_le _ _).trans (by decide)
      have e:=par x
      omega
    have k:=law x z
    rw [mark,q,ZMod.val_zero,Nat.cast_zero,mul_zero,zero_add] at k
    have b: (Q x).val≤1:=Nat.le_of_lt_succ (ZMod.val_lt _)
    have v:0≤D.planeMarkMass x:=Finset.sum_nonneg (fun i _=>by unfold atom; split <;> decide)
    have f:hyper p+ell4 w=0:=(H.form p w).symm.trans q
    by_cases hw:grid (H.Q w)
    · have h:wt (T.eval x)=4:=cond.mpr hw
      rw [if_pos ⟨hw,f⟩]
      omega
    · have h:wt (T.eval x)≠4:=mt cond.mp hw
      rw [if_neg (fun a=>hw a.1)]
      omega
  · rw [D.mark_singular hk ev br hi hr empty _ q,if_neg]
    intro r
    have a:hyper p+ell4 w=1:=(H.form p w).symm.trans q
    exact one_ne_zero (a.symm.trans r.2)

theorem grid_frame_count (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (ns:D.markSum≠0) (Q:Word 6→F) (par:∀ x,2∣wt (T.eval x))
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 6 x)
    (m:D.nConst=13):
    (ellipticFrame.filter (fun w=>grid (H.Q w))).card=2 :=by
  let J:Finset (Word 4):=Finset.univ.filter (fun w=>grid (H.Q w))
  have j:J.card=9:=by
    have e:J.map H.Q.toEquiv.toEmbedding=Finset.univ.filter grid:=by
      ext a
      simp only [J,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨x,p,rfl⟩; exact p
      · intro p
        obtain ⟨x,rfl⟩:=H.Q.surjective a
        exact ⟨x,p,rfl⟩
    rw [←Finset.card_map H.Q.toEquiv.toEmbedding,e,high_grid_card]
  have tot:(∑ x:Word 6,D.planeMarkMass x)=13:=by
    rw [D.mark_mass_total,m]
    rfl
  have mass:=Equiv.sum_comp H.E.toEquiv D.planeMarkMass
  rw [Fintype.sum_prod_type,tot] at mass
  change (∑ p:Word 2,∑ w:Word 4,D.planeMarkMass (H.E (p,w)))=13 at mass
  rw [Finset.sum_comm] at mass
  have lifts (w:Word 4):
      (∑ p:Word 2,D.planeMarkMass (H.E (p,w)))=
      if w∈J then 1+2*(if ell4 w=0 then (1:ℤ) else 0) else 0:=by
    simp only [H.marks_by_grid hk ev hf hi br hr empty ns Q par law,J,Finset.mem_filter,
      Finset.mem_univ,true_and]
    by_cases t:grid (H.Q w)
    · have r:∀ q:F,(∑ p:Word 2,if hyper p+q=0 then (1:ℤ) else 0)=1+2*(if q=0 then 1 else 0):=
        by decide +kernel
      simpa only [t,true_and,ite_true] using r (ell4 w)
    · simp [t]
  simp only [lifts,←Finset.sum_filter] at mass
  rw [Finset.filter_mem_eq_inter,Finset.univ_inter] at mass
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one,j] at mass
  have eq:J.filter (fun w=>ell4 w=0)=ellipticFrame.filter (fun w=>grid (H.Q w)):=by
    ext w
    simp only [J,ellipticFrame,Finset.mem_filter,Finset.mem_univ,true_and]
    have nz:grid (H.Q w)→w≠0:=by
      intro g z
      rw [z,map_zero] at g
      exact g.1 rfl
    tauto
  rw [eq] at mass
  omega

theorem frame_in_coordinates :
    AxesFrame.Frame (ellipticFrame.map H.Q.toEquiv.toEmbedding) :=by
  refine ⟨by rw [Finset.card_map,elliptic_frame_card],fun no=>?_,?_,?_⟩
  · obtain ⟨v,h,q⟩:=Finset.mem_map.mp no
    exact (Finset.mem_filter.mp h).2.1 (H.Q.map_eq_zero_iff.mp q)
  · rw [Finset.sum_map]
    change (∑ w∈ellipticFrame,H.Q w)=0
    rw [←map_sum,elliptic_frame_sum,map_zero]
  · intro a ha b hb ne hh
    obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp ha
    obtain ⟨w,hw,rfl⟩:=Finset.mem_map.mp hb
    have ex:v≠w:=fun t=>ne (congrArg H.Q t)
    have r:H.Q (v+w)∈ellipticFrame.map H.Q.toEquiv.toEmbedding:=by rw [map_add]; exact hh
    obtain ⟨p,hp,eq⟩:=Finset.mem_map.mp r
    have bad : ∀ v w:Word 4,v≠0→ell4 v=0→w≠0→ell4 w=0→v≠w→
        ¬(v+w≠0 ∧ ell4 (v+w)=0):=by
      exact (by decide +kernel : ∀ v w:Word 4,v≠0→ell4 v=0→w≠0→ell4 w=0→v≠w→
        ¬(v+w≠0 ∧ ell4 (v+w)=0))
    have z:v+w∈ellipticFrame:=H.Q.injective eq ▸ hp
    exact bad v w (Finset.mem_filter.mp hv).2.1 (Finset.mem_filter.mp hv).2.2
      (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2 ex (Finset.mem_filter.mp z).2


end Binary57.Chart.SixRankFourNonsing
