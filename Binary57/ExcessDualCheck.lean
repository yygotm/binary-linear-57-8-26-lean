import Binary57.ExcessEvaluation
import Binary57.NineZeroChecks
namespace Binary57.Chart.ExcessEvaluation
open Binary58 BinaryBasics CodeArithmetic Isotropic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1650000

variable {C:BinaryCode 57} {D:Chart C 6 2} {n:ℕ} (T:ExcessEvaluation D n)

theorem check_min_three (hr:Module.finrank F (radical C)=2) (u:Word n) (un:u≠0)
    (orth:∀ x,dot u (T.eval x)=0) : 3≤wt u := by
  have all:D.quotientPair (combinePoints T.point u)=0:=by
    apply LinearMap.ext
    intro x
    rw [D.eval_combine]
    exact orth x
  have v:=D.quotientPair_inj hr (all.trans (map_zero _).symm)
  let S:=Finset.univ.filter (fun i:Fin n=>u i≠0)
  have sums : (∑ i∈S,T.point i)=0 := by
    have a (i:Fin n):u i • T.point i=if u i≠0 then T.point i else 0 := by
      rcases Binary60.Low.bitCases (u i) with h|h <;> simp [h]
    rw [combine_eq] at v
    simp only [a,←Finset.sum_filter] at v
    exact v
  change 3≤S.card
  by_contra! h
  rcases (show S.card=0 ∨ S.card=1 ∨ S.card=2 by omega) with c|c|c
  · apply un
    funext i
    by_contra b
    have s:i∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩
    rw [Finset.card_eq_zero.mp c] at s
    exact Finset.notMem_empty _ s
  · obtain ⟨i,e⟩:=Finset.card_eq_one.mp c
    rw [e,Finset.sum_singleton] at sums
    exact T.nonzero i sums
  · obtain ⟨i,j,ij,e⟩:=Finset.card_eq_two.mp c
    rw [e,Finset.sum_insert (by simpa only [Finset.mem_singleton] using ij),Finset.sum_singleton] at sums
    exact ij (T.inj ((add_eq_zero_iff_eq _ _).mp sums))

 

theorem codim_two_check (hr:Module.finrank F (radical C)=2)
    (rank:Module.finrank F T.eval.range+2=n) (ev:∀ x,2∣wt (T.eval x)) :
    ∃ u:Word n,(∀ x,dot u (T.eval x)=0) ∧ 3≤wt u ∧ 3≤wt (u+1) := by
  let R:=T.eval.range
  let K:=R.dualAnnihilator
  let P:Module.Dual F (Word n):=Binary60.dotLin (fun _=>1)
  have ps:P∈K:=by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro x hx
    obtain ⟨v,rfl⟩:=hx
    have h:((wt (T.eval v)):F)=0:=(ZMod.natCast_eq_zero_iff _ 2).mpr (ev v)
    rw [wt,norm_eq_sum,Nat.cast_sum] at h
    simpa only [P,Binary60.dotLin,dot,mul_one,LinearMap.coe_mk,AddHom.coe_mk,ZMod.natCast_zmod_val] using h
  have dim:Module.finrank F K=2:=by
    have e:=Subspace.finrank_add_finrank_dualAnnihilator_eq R
    rw [Module.finrank_fin_fun] at e
    change Module.finrank F R+Module.finrank F K=n at e
    change Module.finrank F R+2=n at rank
    omega
  let p:K:=⟨P,ps⟩
  obtain ⟨l,l0,lp⟩:∃ l:K,l≠0 ∧ l≠p:=by
    by_contra! h
    let L:Submodule F (Module.Dual F (Word n)):=Submodule.span F {P}
    have sub:K≤L:=by
      intro x hx
      let y:K:=⟨x,hx⟩
      by_cases z:y=0
      · have x0:x=0:=congrArg Subtype.val z
        rw [x0]; exact L.zero_mem
      · have eq:y=p:=h y z
        have xP:x=P:=congrArg Subtype.val eq
        rw [xP]
        exact Submodule.subset_span (Set.mem_singleton _)
    have lb:=Submodule.finrank_mono sub
    have ub:Module.finrank F L≤1:=(finrank_span_le_card ({P}:Set (Module.Dual F (Word n)))).trans (by simp)
    omega
  let u:Word n:=fun i=>l.val (unit n i)
  have dl (x:Word n):dot u x=l.val x:=by
    conv_rhs => rw [←decompose x]
    simp only [map_sum,map_smul,smul_eq_mul,dot,u]
    exact Finset.sum_congr rfl (fun j _=>mul_comm _ _)
  have pd (x:Word n):P x=dot (1:Word n) x:=by
    change dot x (1:Word n)=dot (1:Word n) x
    exact dot_comm _ _
  have u0:u≠0:=by
    intro z
    apply l0
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rw [←dl,z]
    simp [dot]
  have u1:u+1≠0:=by
    intro z
    apply lp
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change l.val x=P x
    rw [←dl,pd]
    have h:u=1:=(add_eq_zero_iff_eq _ _).mp z
    rw [h]
  have van (x:Word 6):dot u (T.eval x)=0:=(dl _).trans ((Submodule.mem_dualAnnihilator _).mp l.property _ ⟨x,rfl⟩)
  have van' (x:Word 6):dot (u+1) (T.eval x)=0:=by
    rw [dot_add_left,van,←pd,(Submodule.mem_dualAnnihilator _).mp ps _ ⟨x,rfl⟩,add_zero]
  exact ⟨u,van,T.check_min_three hr u u0 van,T.check_min_three hr (u+1) u1 van'⟩

end Binary57.Chart.ExcessEvaluation
