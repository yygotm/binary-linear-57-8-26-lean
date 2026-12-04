import Binary57.Aux24IncidenceStructure
import Binary57.NineAux28Frame

namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped BigOperators Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 2480000

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem aux24_elliptic_incidence {n:ℕ} (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (h:ℕ) (m:D.nConst=2*h+1) (ns:D.markSum≠0) (w:mass (D.auxG h)=24)
    (T:ExcessEvaluation D n) (L:Submodule F (Word 6)) (Q:L→F)
    (dim:Module.finrank F L=4) (qz:Q 0=0) (gauss:(∑ x:L,sign (Q x))= -4)
    (off:∀ i,D.auxG h (T.point i)=0)
    (iL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks h p.val)
    (oL:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks h p)
    (i:Fin n):
    (∑ x:L,if Q x=0 then ((T.eval x.val i).val:ℤ) else 0)=2:=by
  let g:=D.auxG h
  have eval (x:Word 6) (nx:x≠0):
      D.multEval (fun y=>((g y).val:ℤ)) x+2*(wt (T.eval x):ℤ)=
        16+4*((D.qBase x).val:ℤ)+8*D.signedMarks h x:=by
    have t:=D.aux_eval19 hk ev br hr hf h m ns x nx
    rw [D.eval_decomposition hk ev br hr h m,←T.eval_weight] at t
    exact t
  have inL (x:L) (nx:x.val≠0):D.multEval (fun y=>((g y).val:ℤ)) x.val=16-8*(Q x).val:=by
    have t:=eval x.val nx
    have e:=iL x nx
    omega
  have outL (x:Word 6) (nx:x∉L):D.multEval (fun y=>((g y).val:ℤ)) x=12:=by
    have t:=eval x (fun e=>nx (e ▸ L.zero_mem))
    have e:=oL x nx
    omega
  obtain ⟨a,b⟩:=D.aux24_recover_walsh hr L Q qz g w inL outL
  have phase:=D.aux24_signed_restriction hr g L Q a b (T.point i)
  let Q':L→F:=fun x=>Q x+1
  let g':Word 6→F:=fun x=>g x+1
  have flip : ∀ a:F,sign (a+1)=-sign a :=by decide
  have sum:(∑ x:L,sign (Q' x))=4:=by
    simp only [Q',flip,Finset.sum_neg_distrib,gauss]
    decide
  have signed:(∑ u:L,sign (Q' u)*D.pk (T.point i) u.val)=4*sign (g' (T.point i)):=by
    simp only [Q',g',flip,neg_mul,Finset.sum_neg_distrib,phase,mul_neg]
  have off':g' (T.point i)=1:=by change g (T.point i)+1=1; rw [show g (T.point i)=0 from off i,zero_add]
  have I:=D.aux24_positive_incidence L Q' dim sum g' (T.point i) signed
  dsimp only at I
  have active:¬∀ x:L,D.quotientPair (T.point i) x.val=0:=fun f=>
    (zero_ne_one : (0:F)≠1) ((I.1 f).1.symm.trans off')
  have law:=I.2 active
  rw [off',show sign (1:F)= -1 by decide] at law
  have iff : ∀ x:L,Q' x=1↔Q x=0:=fun x=>(by decide : ∀ a:F,a+1=1↔a=0) (Q x)
  change (∑ x:L,if Q' x=1 then ((T.eval x.val i).val:ℤ) else 0)=2 at law
  simpa only [iff] using law

theorem aux24_elliptic_frame_weights {n:ℕ} (T:ExcessEvaluation D n)
    (L:Submodule F (Word 6)) (Q:L→F) (q0:Q 0=0)
    (inc:∀ i:Fin n,(∑ x:L,if Q x=0 then ((T.eval x.val i).val:ℤ) else 0)=2):
    (∑ x∈(Finset.univ:Finset L).filter (fun x=>x≠0∧Q x=0),(wt (T.eval x.val):ℤ))=2*n:=by
  simp only [wt,norm_eq_sum,Nat.cast_sum,Finset.sum_comm (t:=Finset.univ)]
  have e (i:Fin n): (∑ x∈(Finset.univ:Finset L).filter (fun x=>x≠0∧Q x=0),
      ((T.eval x.val i).val:ℤ))=2:=by
    rw [Finset.sum_filter]
    have eq (x:L):
        (if x≠0∧Q x=0 then ((T.eval x.val i).val:ℤ) else 0)=
          (if Q x=0 then ((T.eval x.val i).val:ℤ) else 0):=by
      by_cases h:x=0
      · rw [h,q0]
        simp only [Submodule.coe_zero,map_zero,Pi.zero_apply,ZMod.val_zero,Nat.cast_zero,ite_self]
      · simp only [h,true_and,ne_eq,not_false_eq_true]
    exact (Finset.sum_congr rfl (fun x _=>eq x)).trans (inc i)
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Binary57.Chart
