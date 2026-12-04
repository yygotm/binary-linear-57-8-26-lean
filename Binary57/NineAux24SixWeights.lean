import Binary57.NineAux24ChecksNormal
import Binary57.Aux24IncidenceStructure
namespace Binary57.NineAux24
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2250000

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 7}
  {L:Submodule F (Word 6)} (H:CheckModel T L)

include H in
theorem check_injective:Function.Injective T.eval:=by
  intro x y e
  obtain ⟨a,rfl⟩:=H.E.surjective x
  obtain ⟨b,rfl⟩:=H.E.surjective y
  have z:=congrArg (Binary57.Cost.permute H.perm) e
  rw [H.eval,H.eval] at z
  exact congrArg H.E (evenSeven_inj z)

include H in
theorem check_sum_in (ns:D.markSum≠0) (s:D.qBase D.markSum=1)
    (l:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks 4 p)
    (zero:D.planeMarkMass D.markSum=0):D.markSum∈L:=by
  by_contra h
  have e:=l _ h
  rw [s,ZMod.val_one,signedMarks,zero,atom,if_pos rfl,show eps 4= -1 by decide] at e
  have z:wt (T.eval D.markSum)=0:=by omega
  exact ns ((check_injective H) ((hammingNorm_eq_zero.mp z).trans T.eval.map_zero.symm))

theorem check_sum_two (ns:D.markSum≠0) (s:D.qBase D.markSum=1) (sumIn:D.markSum∈L)
    (Q:L→F)
    (l:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=2*((D.qBase p.val).val:ℤ)+
      4*(Q p).val+4*D.signedMarks 4 p.val)
    (zero:D.planeMarkMass D.markSum=0):wt (T.eval D.markSum)=2∧Q ⟨D.markSum,sumIn⟩=1:=by
  have e:=l ⟨D.markSum,sumIn⟩ ns
  change (wt (T.eval D.markSum):ℤ)=2*((D.qBase D.markSum).val:ℤ)+
    4*(Q ⟨D.markSum,sumIn⟩).val+4*D.signedMarks 4 D.markSum at e
  rw [s,ZMod.val_one,signedMarks,zero,atom,if_pos rfl,show eps 4= -1 by decide] at e
  rcases Binary60.Low.bitCases (Q ⟨D.markSum,sumIn⟩) with q|q
  · rw [q,ZMod.val_zero] at e; omega
  · rw [q,ZMod.val_one] at e; exact ⟨by omega,q⟩

theorem weight_classes (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (Q:L→F) (h:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (l:∀ x:L,x.val≠0→(wt (T.eval x.val):ℤ)=2*((D.qBase x.val).val:ℤ)+
      4*(Q x).val+4*D.signedMarks 4 x.val)
    (x:L):
    (wt (T.eval x.val)=2→(Q x=1↔x.val=D.markSum)) ∧
      (wt (T.eval x.val)=6→Q x=1) :=by
  have t (w:wt (T.eval x.val)=2∨wt (T.eval x.val)=6):D.qBase x.val=1 :=by
    have e:=h x.val
    rw [if_pos x.property,add_zero] at e
    change (↑(wt (T.eval x.val)/2):F)=D.qBase x.val at e
    rcases w with w|w <;> rw [w] at e <;> exact e.symm
  have law (w:wt (T.eval x.val)=2∨wt (T.eval x.val)=6):
      (wt (T.eval x.val):ℤ)=2+4*(Q x).val-(if x.val=D.markSum then 4 else 0):=by
    have x0:x.val≠0:=fun e=>by
      rw [e,map_zero,show wt (0:Word 7)=0 by decide] at w
      exact w.elim (by decide) (by decide)
    have p:=l x x0
    rw [t w,ZMod.val_one,signedMarks,D.mark_singular hk ev br hi hr empty _ (t w),
      zero_add,eps,atom] at p
    by_cases e:x.val=D.markSum <;> simp only [e,ite_true,ite_false] at p ⊢ <;> omega
  constructor
  · intro w
    have e:=law (Or.inl w)
    rw [w] at e
    by_cases q:x.val=D.markSum <;> simp only [q,ite_true,ite_false,true_iff,iff_false] at e ⊢
    · apply iff_true_intro
      exact (Binary60.Low.bitCases (Q x)).resolve_left (by intro a; rw [a,ZMod.val_zero] at e; omega)
    · intro a; rw [a,ZMod.val_one] at e; omega
  · intro w
    have e:=law (Or.inr w)
    rw [w] at e
    exact (Binary60.Low.bitCases (Q x)).resolve_left (by
      intro z
      rw [z,ZMod.val_zero] at e
      split at e <;> omega)

end Binary57.NineAux24
