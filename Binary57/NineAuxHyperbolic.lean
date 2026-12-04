import Binary57.NineAuxKernel28
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {C:BinaryCode 57} (D:Chart C 6 2)

private theorem kernel_hyperbolic (Q:Word 6→F) (B:DualPair (Word 6))
    (addQ:∀ a b,Q (a+b)=Q a+Q b+B b a)
    (K:Submodule F (Word 6)) (s₀:Word 6) (hs:s₀∈K) (q:Q s₀=1)
    (dim:Module.finrank F K=2)
    (r:∀ x∈K,Q x=if x=s₀ then 1 else 0) :
    ∃ a b:Word 6,a∈K ∧ b∈K ∧ a+b=s₀ ∧
      Q a=0 ∧ Q b=0 ∧ B a b=1 := by
  let s:K:=⟨s₀,hs⟩
  have card:Fintype.card K=4:=by rw [Module.card_eq_pow_finrank (K:=F),dim]; decide
  obtain ⟨a,an,as'⟩:∃ a:K,a≠0 ∧ a≠s:=by
    by_contra! h
    have incl: (Finset.univ:Finset K)⊆{0,s}:=by
      intro x _
      simp only [Finset.mem_insert,Finset.mem_singleton]
      exact or_iff_not_imp_left.mpr (h x)
    have b:=Finset.card_le_card incl
    have t:=Finset.card_insert_le (0:K) ({s}:Finset K)
    rw [Finset.card_singleton] at t
    rw [Finset.card_univ,card] at b
    omega
  let b:K:=s+a
  have sA:a.val≠s₀:=fun e=>as' (Subtype.ext e)
  have sB:b.val≠s₀:=by
    intro e
    apply an
    apply Subtype.ext
    change s₀+a.val=s₀ at e
    exact add_left_cancel (e.trans (add_zero s₀).symm)
  have qa:Q a.val=0:=(r a.val a.property).trans (by rw [if_neg sA])
  have qb:Q b.val=0:=(r b.val b.property).trans (by rw [if_neg sB])
  have add:a.val+b.val=s₀:=by
    change a.val+(s₀+a.val)=s₀
    funext j
    exact (by decide : ∀ u v:F,u+(v+u)=v) _ _
  refine ⟨a.val,b.val,a.property,b.property,add,qa,qb,?_⟩
  have h:=addQ b.val a.val
  rw [add_comm b.val a.val] at h
  rw [add,q,qa,qb,add_zero,zero_add] at h
  exact h.symm

 

theorem nine_aux28_hyperbolic (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (T:ExcessEvaluation D 5) (Q:Word 6→F)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 4 x)
    (sn:D.markSum≠0) (q:D.qBase D.markSum=1) (dim:Module.finrank F T.eval.ker=2) :
    ∃ a b:Word 6,a∈T.eval.ker ∧ b∈T.eval.ker ∧ a+b=D.markSum ∧
      D.qBase a=0 ∧ D.qBase b=0 ∧ D.quotientPair a b=1 := by
  obtain ⟨hs,r⟩:=D.nine_aux28_kernel hk ev br hi hr empty T Q law sn
  exact kernel_hyperbolic D.qBase D.quotientPair (D.base_add ev) T.eval.ker D.markSum (hs q) q dim
    (fun x hx=>(r x hx).trans (by rw [q]))

end Binary57.Chart
