import Binary57.ExactAuxProfile
import Binary57.ExcessEvaluation
import Binary57.EllipticKernelBound
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem eval_aux_twenty_eight (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (h:ℕ) (m:D.nConst=2*h+1) (nz:D.markSum≠0) (mg:mass (D.auxG h)=28) :
    ∃ Q:Word 6→F,Q 0=0 ∧ ∀ x:Word 6,x≠0→
      D.multEval D.excess x=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x := by
  obtain ⟨E,Q,f,signs,p⟩:=D.same_mass_dual hr _ (D.aux_quadratic ev h) (Or.inl mg)
  refine ⟨Q,by rw [f,map_zero,CharTwo.add_self_eq_zero],fun x nx=>?_⟩
  have a:=D.aux_eval19 hk ev br hr hf h m nz x nx
  rw [D.eval_decomposition hk ev br hr h m] at a
  have b:=D.evaluation_from_walsh hr (D.auxG h) x nx
  rw [signs,mg,(by decide : ∀ t:F,sign t=1-2*(t.val:ℤ))] at b
  omega

theorem six_aux_embedding (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (hf:full C) (hi:Function.Injective (column C))
    (empty:nonsing C=∅) (h:ℕ) (lo:5≤h) (up:h≤7) (m:D.nConst=2*h+1) (ns:D.markSum≠0)
    (mg:mass (D.auxG h)=28) :
    ∃ (T:ExcessEvaluation D 6) (Q:Word 6→F),
      (∀ x,2∣wt (T.eval x)) ∧
      (∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x) ∧
      (4≤Module.finrank F T.eval.range ∧ Module.finrank F T.eval.range≤5) := by
  obtain ⟨n,bit,_⟩:=D.excess_support_profile hk hd ev br hr hf hi empty h (by omega) up m ns (Or.inr mg)
  rw [if_neg (by omega : h≠4),mg] at n
  obtain ⟨T⟩:=ExcessEvaluation.exists_of_bits D 6 bit (n.trans (by decide))
  obtain ⟨Q,q0,eval⟩:=D.eval_aux_twenty_eight hk ev hf br hr h m ns mg
  have law (x:Word 6) (nx:x≠0):(wt (T.eval x):ℤ)=
      2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x :=(T.eval_weight x).trans (eval x nx)
  have even (x:Word 6):2∣wt (T.eval x):=by
    by_cases z:x=0
    · simp [z,wt]
    · have e:=law x z; omega
  refine ⟨T,Q,even,law,?_⟩
  have k:=D.excess_kernel_dim hk hd ev br hr hf hi empty h m ns mg T.eval.ker
    (fun x=>by rw [←T.eval_weight,(LinearMap.mem_ker.mp x.property),show wt (0:Word 6)=0 by decide]; rfl)
  have a:=T.eval.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at a
  have below:4≤Module.finrank F T.eval.range:=by omega
  have nn:T.eval.range≠⊤:=by
    intro top
    obtain ⟨x,e⟩:=LinearMap.range_eq_top.mp top (Pi.single (0:Fin 6) (1:F))
    have f:=even x
    rw [e,show wt (Pi.single (0:Fin 6) (1:F):Word 6)=1 by decide] at f
    exact (by decide : ¬ (2:ℕ)∣1) f
  have cap:Module.finrank F T.eval.range<Module.finrank F (Word 6):=
    Submodule.finrank_lt nn
  rw [Module.finrank_fin_fun] at cap
  exact ⟨below,by omega⟩
end Binary57.Chart
