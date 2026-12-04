import Binary57.RecoverAux24Walsh
import Binary57.Aux24Pairing
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic Symplectic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem positive_incidence {n:ℕ} (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (h:ℕ) (m:D.nConst=2*h+1) (ns:D.markSum≠0) (w:mass (D.auxG h)=24)
    (T:ExcessEvaluation D n) (L:Submodule F (Word 6)) (Q:L→F)
    (dim:Module.finrank F L=4) (qz:Q 0=0) (gauss:(∑ x:L,sign (Q x))=4)
    (off:∀ i,D.auxG h (T.point i)=0)
    (iL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks h p.val)
    (oL:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks h p)
    (i:Fin n):
    (∑ x:L,if Q x=1 then ((T.eval x.val i).val:ℤ) else 0)=
      if ∃ x:L,T.eval x.val i=1 then 4 else 0 :=by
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
  have F:=D.aux24_signed_restriction hr g L Q a b (T.point i)
  have I:=D.aux24_positive_incidence L Q dim gauss g (T.point i) F
  dsimp only at I
  by_cases active:∃ x:L,T.eval x.val i=1
  · rw [if_pos active]
    have no:¬∀ x:L,D.quotientPair (T.point i) x.val=0:=by
      obtain ⟨x,one⟩:=active
      intro z
      exact one_ne_zero (one.symm.trans (z x))
    change (∑ x:L,if Q x=1 then ((D.quotientPair (T.point i) x.val).val:ℤ) else 0)=4
    rw [I.2 no,show g (T.point i)=0 from off i]
    decide
  · rw [if_neg active]
    have z:∀ x:L,D.quotientPair (T.point i) x.val=0:=fun x=>
      (Binary60.Low.bitCases _).resolve_right (fun e=>active ⟨x,e⟩)
    exact (I.1 z).2

def quad4 (ell:Bool) (x:Word 4):F:=if ell then ell4 x else hyp4 x

theorem auxiliary_quad4 {L:Submodule F (Word 6)} (Q:L→F)
    (degree:degreeLE 2 Q) (zero:Q 0=0) (dim:Module.finrank F L=4)
    (ell:Bool) (g:(∑ x:L,sign (Q x))=if ell then -4 else 4):
    ∃ E:Word 4≃ₗ[F] L,∀ x,Q (E x)=quad4 ell x :=by
  let E:Word 4≃ₗ[F] L:=LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun,dim])
  let q (x:Word 4):F:=Q (E x)
  have q0:q 0=0:=by unfold q; rw [map_zero,zero]
  have d:degreeLE 2 q:=degree_precomp 2 E.toLinearMap.toAddMonoidHom Q degree
  let A:=CodeArithmetic.polarMap d
  let B:DualPair (Word 4):={
    toFun:=fun x=>Binary60.dotLin (A x)
    map_add':=fun a b=>LinearMap.ext (fun z=>by
      change dot z (A (a+b))=dot z (A a)+dot z (A b)
      rw [map_add,dot_add_right])
    map_smul':=fun c w=>LinearMap.ext (fun z=>by
      change dot z (A (c • w))=c*dot z (A w)
      rw [map_smul]
      exact (by decide +kernel : ∀ c:F,∀ a b:Word 4,dot a (c • b)=c*dot a b) c z (A w)) }
  have sq:=gauss_squared (hasPolar_of_degree d)
  have sum:(∑ x:Word 4,sign (q x))=if ell then -4 else 4:=
    (Equiv.sum_comp E.toEquiv (fun y:L=>sign (Q y))).trans g
  have ss:(∑ x:Word 4,sign (q x))^2=16:=by rw [sum]; cases ell <;> decide
  rw [ss] at sq
  have eq:(2:ℤ)^(8-Module.finrank F A.range)=16:=(sq.resolve_left (by decide)).symm
  have up:Module.finrank F A.range≤4:=by have t:=Submodule.finrank_le A.range; rwa [Module.finrank_fin_fun] at t
  have dimA:Module.finrank F A.range=4:=
    (by decide : ∀ k:Fin 5,(2:ℤ)^(8-k.val)=16→k.val=4) ⟨_,Nat.lt_succ_of_le up⟩ eq
  have inj:Function.Injective A:=by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have t:=A.finrank_range_add_finrank_ker
    rw [dimA,Module.finrank_fin_fun] at t
    omega
  have polar (x y:Word 4):q (x+y)=q x+q y+B x y:=by
    change _=q x+q y+dot y (A x)
    have t:=hasPolar_of_degree d y x
    rw [q0,add_zero,add_comm y x,add_comm (q y) (q x)] at t
    exact t
  have alt (x:Word 4):B x x=0:=by
    have t:=polar x x
    rw [(by decide : ∀ x:Word 4,x+x=0),q0,CharTwo.add_self_eq_zero,zero_add] at t
    exact t.symm
  have sym (x y:Word 4):B x y=B y x:=by
    have h:=polar x y
    rw [add_comm x y,polar y x,add_comm (q y) (q x)] at h
    exact (add_left_cancel h).symm
  have bi:Function.Injective B:=by
    intro x y e
    apply inj
    have h (i:Fin 4):dot (unit 4 i) (A x)=dot (unit 4 i) (A y):=DFunLike.congr_fun e (unit 4 i)
    exact (by decide : ∀ a b:Word 4,(∀ i:Fin 4,dot (unit 4 i) a=dot (unit 4 i) b)→a=b) _ _ h
  obtain ⟨J,j⟩:=standard_exists 2 _ B alt sym bi (by rw [Module.finrank_fin_fun])
  let N:DualPair (Word 4):=J.toLinearMap.dualMap.comp (B.comp J.toLinearMap)
  have ai:Function.Injective N:=by
    intro a b e
    apply J.injective
    apply bi
    exact (LinearMap.dualMap_injective_of_surjective J.surjective) e
  let f (w:Word 4):F:=q (J w)
  have f0:f 0=0:=by unfold f; rw [map_zero,q0]
  have ff (a b:Word 4):f (a+b)=f a+f b+N a b:=by
    unfold f
    rw [map_add,polar]
    rfl
  have p (a b:Word 4):quad4 ell (a+b)=quad4 ell a+quad4 ell b+N a b:=by
    have e:N a b=stdPair 2 0 a b:=j a b
    rw [e]
    exact (by decide +kernel : ∀ c:Bool,∀ a b:Word 4,
      quad4 c (a+b)=quad4 c a+quad4 c b+stdPair 2 0 a b) ell a b
  have sumf:(∑ x:Word 4,sign (f x))=if ell then -4 else 4:=
    (Equiv.sum_comp J.toEquiv (fun x=>sign (q x))).trans sum
  have sg:(∑ x:Word 4,sign (quad4 ell x))=if ell then -4 else 4:=
    (by decide +kernel : ∀ e:Bool,(∑ x:Word 4,sign (quad4 e x))=if e then -4 else 4) ell
  obtain ⟨V,v⟩:=refinement_equiv N (fun x=>alt (J x)) (fun x y=>sym (J x) (J y)) ai
    f (quad4 ell) f0 (by cases ell <;> decide) ff p (sg.trans sumf.symm)
    (by rw [sumf]; cases ell <;> decide)
  exact ⟨V.trans (J.trans E),v⟩

end Binary57.Chart
