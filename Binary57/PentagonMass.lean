import Binary57.PentagonBasis
import Binary57.PentagonModel
import Binary57.MassModel
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks ScalarLinear
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
variable {C:BinaryCode 57} (D:Chart C 6 2) (m:D.nConst=5)

theorem pentagon_quadratic (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (onto:Function.Surjective (D.siteEval m)) :
    ∃ (e:Equiv.Perm (Fin 5)) (J:Word 6≃ₗ[F] Word 6),
      (∀ i:Fin 5,J (PentagonModel.mark i)=D.markedAt m (e i)) ∧
      ∀ x,D.qBase (J x)=PentagonModel.q x := by
  obtain ⟨e,J,front,edge,one,gram⟩:=D.pentagon_basis m hk hd ev br hr empty onto
  let Q (x:Word 6):F:=D.qBase (J x)
  let P:DualPair (Word 6):=J.toLinearMap.dualMap.comp (D.quotientPair.comp J.toLinearMap)
  have Q_add (x y:Word 6):Q (x+y)=Q x+Q y+P x y := by
    change D.qBase (J (x+y))=_
    rw [map_add,D.base_add_symm ev]; rfl
  have Q_zero:Q 0=0:=by simp [Q,qBase,halfBit]
  have q0 (i:Fin 5):Q (Isotropic.unit 6 i.castSucc)=0:=by
    change D.qBase (J (Isotropic.unit 6 i.castSucc))=_
    rw [front]; exact D.markedAt_q m hk ev (by omega) hr empty _
  have ax (i:Fin 6):Q (Isotropic.unit 6 i)=PentagonModel.q (Isotropic.unit 6 i):=by
    refine Fin.lastCases ?_ (fun j=>?_) i
    · change D.qBase (J (Isotropic.unit 6 (Fin.last 5)))=_
      rw [one]; decide
    · rw [q0]; exact ((by decide : ∀ i:Fin 5,PentagonModel.q (Isotropic.unit 6 i.castSucc)=0) j).symm
  have b (i j:Fin 6):P (Isotropic.unit 6 i) (Isotropic.unit 6 j)=
      PentagonModel.pair (Isotropic.unit 6 i) (Isotropic.unit 6 j) := by
    change D.quotientPair (J (Isotropic.unit 6 i)) (J (Isotropic.unit 6 j))=_
    refine Fin.lastCases ?_ (fun a=>?_) i
    · refine Fin.lastCases ?_ (fun b=>?_) j
      · change dot (D.word (J (Isotropic.unit 6 (Fin.last 5))) 0).val (D.word (J (Isotropic.unit 6 (Fin.last 5))) 0).val=_
        rw [Symplectic.alternating ev]; decide
      · rw [front,show D.quotientPair (J (Isotropic.unit 6 (Fin.last 5))) (D.markedAt m (e b))=
          D.quotientPair (D.markedAt m (e b)) (J (Isotropic.unit 6 (Fin.last 5))) from dot_comm _ _,edge]
        exact (by decide : ∀ x:Fin 5,(if x=0 then (1:F) else 0)=
          PentagonModel.pair (Isotropic.unit 6 (Fin.last 5)) (Isotropic.unit 6 x.castSucc)) b
    · refine Fin.lastCases ?_ (fun b=>?_) j
      · rw [front,edge]
        exact (by decide : ∀ x:Fin 5,(if x=0 then (1:F) else 0)=
          PentagonModel.pair (Isotropic.unit 6 x.castSucc) (Isotropic.unit 6 (Fin.last 5))) a
      · rw [front,front,gram]
        exact (by decide : ∀ a b:Fin 5,FiveAbstractGraph.entry (FiveAbstractGraph.candidate 2) a b=
          PentagonModel.pair (Isotropic.unit 6 a.castSucc) (Isotropic.unit 6 b.castSucc)) a b
  have qq:=quadratic_basis_ext Q PentagonModel.q P PentagonModel.pair Q_add PentagonModel.q_add
    Q_zero (by decide) ax (fun i j=>by rw [Q_add,PentagonModel.q_add,ax,ax,b])
  exact ⟨e,J,front,congrFun qq⟩

theorem pentagon_mass_model (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (onto:Function.Surjective (D.siteEval m)) :
    ∃ M:MassModel D PentagonModel.v,∀ x,PentagonModel.v x=4→∀ u,D.ht (M.coord x) u≤3 := by
  obtain ⟨e,J,front,Q⟩:=D.pentagon_quadratic m hk hd ev br hr empty onto
  have B (x y:Word 6):D.quotientPair (J x) (J y)=PentagonModel.p x y:=by
    have h:=Q (x+y)
    rw [map_add,D.base_add_symm ev,Q,Q,PentagonModel.q_add] at h
    exact add_left_cancel h
  have W (x:Word 6):D.aConst (J x)=∑ i:Fin 5,(PentagonModel.p (PentagonModel.mark i) x).val := by
    have h:=D.site_weight m (J x)
    rw [wt,norm_eq_sum,←Equiv.sum_comp e (fun i=>(D.siteEval m (J x) i).val)] at h
    have t (i:Fin 5):(D.siteEval m (J x) (e i)).val=(PentagonModel.p (PentagonModel.mark i) x).val := by
      rw [D.markedAt_eval m hr,←front,B]
    simp only [t] at h; exact h.symm
  have mass (x:Word 6) (nx:x≠0):D.layerMass (J x)=PentagonModel.v x:=by
    have h:=D.heights_plane hk ev (by omega) (J x)
    rw [W,Q,m] at h; unfold PentagonModel.v; rw [if_neg nx]
    change 2*D.layerMass (J x)=_ at h
    simp only [Nat.cast_sum] at h
    omega
  refine ⟨⟨J,mass⟩,fun x hx u=>?_⟩
  have ⟨q,w⟩:=PentagonModel.four x hx
  let c:=D.word (J x) u
  have qc:halfBit c.val=1:=(D.q_descends hk ev (by omega) (J x) u).trans ((Q x).trans q)
  have nz:c≠0:=fun z=>by have h:=qc; rw [z] at h; simp [halfBit] at h
  have nr:c∉radical C:=fun rr=>one_ne_zero (qc.symm.trans
    (singular_radical_of_unbalanced hk ev (by omega : delta C≠128) rr))
  obtain ⟨i,iz⟩:=active_bit nz
  have hc:D.ht (J x) u=height c.val:=rfl
  have product:=product_identity hk hf hi ev (by omega) c nr i iz
  have lower:=product_nonneg hd ev c i iz
  have s:=lambda_counts c
  have sel:selected C=D.group 0:=marked_group D hr
  have a: ones (selected C) c=D.aConst (J x):=by
    rw [sel]; unfold ones aConst
    apply Finset.sum_congr rfl; intro j mj
    rw [D.eval,show D.restriction j=0 from (Finset.mem_filter.mp mj).2,AddMonoidHom.zero_apply,add_zero]
  have aa:ones (D.group 0) c=D.aConst (J x):=sel ▸ a
  rw [sel,←nConst,m,empty,Finset.card_empty,aa,W,w] at s
  norm_num [ones] at s
  have o:bitOdd c.val=0:=by
    have h:=odd_sign ev c
    rw [chi,qc,show sign (1:F)= -1 by decide] at h
    omega
  have t:=t_split (ev c); rw [o,add_zero] at t
  rw [gamma,br,o] at product
  norm_num at product
  change D.ht (J x) u≤3
  omega
end Binary57.Chart
