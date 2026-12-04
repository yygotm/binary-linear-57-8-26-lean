import Binary57.NineFrameEval
import Binary57.FiveEvenGramModel
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem frame_type (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (eight:D.goodSupport.card=8)
    (e:Fin 7≃D.frameSites) :
    let z:=fun i:Fin 7=>(e i).val
    let t:=D.evalPoints z
    ∃ u:Word 6, (wt (t u)=2 ∨ wt (t u)=6) ∧
      ∀ i:Fin 7,D.qBase (z i)=0 ↔ t u i=1 := by
  dsimp only
  let z:=fun i:Fin 7=>(e i).val
  let T:=D.evalPoints z
  obtain ⟨inj,onto,gram⟩:=D.frame_eval ev hr eight e
  obtain ⟨frame,high⟩:=D.frame_dot ev hr eight e
  let J:Word 6≃ₗ[F] Word 6:=(LinearEquiv.ofInjective evenSeven evenSeven_inj).trans
    ((LinearEquiv.ofEq _ _ (evenSeven_range.trans onto.symm)).trans (LinearEquiv.ofInjective T inj).symm)
  have comm (x:Word 6):T (J x)=evenSeven x:=by
    have f:((LinearEquiv.ofInjective T inj) (J x)).val=evenSeven x:=by dsimp [J]; simp
    exact f
  have comm' (x:Word 6):evenSeven (J.symm x)=T x:=by rw [←comm,J.apply_symm_apply]
  let Q (x:Word 6):F:=paritySeven (J.symm x)
  have qeval (x:Word 6):Q x=((wt (T x)/2:ℕ):F):=by
    change paritySeven (J.symm x)=_
    rw [paritySeven,comm']
  have Q_add (x y:Word 6):Q (x+y)=Q x+Q y+D.quotientPair x y:=by
    change paritySeven (J.symm (x+y))=_
    rw [map_add,paritySeven_add]
    change Q x+Q y+dot (evenSeven (J.symm y)) (evenSeven (J.symm x))=_
    rw [comm',comm',dot_comm,gram]
  have Q_zero:Q 0=0:=by change paritySeven (J.symm 0)=0; rw [map_zero]; decide
  have Dz:D.qBase 0=0:=by simp [qBase,halfBit]
  let l:Word 6→ₗ[F] F := {
    toFun := fun x=>D.qBase x-Q x
    map_add' := fun x y=>by rw [D.base_add_symm ev,Q_add]; abel
    map_smul' := fun b x=>by
      rcases Binary60.Low.bitCases b with rfl|rfl <;> simp [Dz,Q_zero] }
  have ontoB : Function.Surjective D.quotientPair := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (by rw [LinearMap.finrank_range_of_inj (D.quotientPair_inj hr),Subspace.dual_finrank_eq]))
  obtain ⟨u,eu⟩:=ontoB l
  have shift (x:Word 6):D.quotientPair u x=D.qBase x-Q x:=DFunLike.congr_fun eu x
  have sums:=Equiv.sum_comp (Equiv.addRight u) (fun x:Word 6=>sign (Q x))
  change (∑ x:Word 6,sign (Q (x+u)))=∑ x:Word 6,sign (Q x) at sums
  have translate (x:Word 6):sign (Q (x+u))=sign (D.qBase x)*sign (Q u):=by
    rw [←sign_add,Q_add,show D.quotientPair x u=D.quotientPair u x from dot_comm _ _,shift]
    congr 1
    abel
  simp only [translate,←Finset.sum_mul] at sums
  have sumQ : (∑ x:Word 6,sign (Q x))=8:=by
    rw [←Equiv.sum_comp J.toEquiv (fun x:Word 6=>sign (Q x))]
    change (∑ x:Word 6,sign (paritySeven (J.symm (J x))))=8
    simp only [J.symm_apply_apply]
    decide +kernel
  have sumD:=D.sign_plane hk ev (by omega : delta C≠128)
  rw [br] at sumD
  rw [sumQ,show (∑ x:Word 6,sign (D.qBase x))= -8 by omega] at sums
  have one:Q u=1:=by
    rcases Binary60.Low.bitCases (Q u) with h|h
    · rw [h,show sign (0:F)=1 by decide] at sums; norm_num at sums
    · exact h
  have legal (x:Word 6):dot (T x) (fun _=>1)=0:=by
    have r:T x∈T.range:=⟨x,rfl⟩
    rw [onto,LinearMap.mem_ker] at r
    exact r
  refine ⟨u,?_,fun i=>?_⟩
  · rw [qeval] at one
    exact (by decide +kernel : ∀ y:Word 7,dot y (fun _=>1)=0→((wt y/2:ℕ):F)=1→wt y=2 ∨ wt y=6) _ (legal u) one
  · have qz:Q (z i)=1:=by
      rw [qeval,frame]
      exact (by decide : ∀ i:Fin 7,((wt (fun j:Fin 7=>if j=i then (0:F) else 1)/2:ℕ):F)=1) i
    have rel:=shift (z i)
    rw [←gram,frame,qz] at rel
    have xx:(dot (T u) (fun j=>if j=i then 0 else 1))=T u i:=
      (by decide +kernel : ∀ y:Word 7,∀ i:Fin 7,dot y (fun _=>1)=0→dot y (fun j=>if j=i then 0 else 1)=y i) _ i (legal u)
    rw [xx] at rel
    rw [rel]; exact (by decide : ∀ a:F,a=0 ↔ a-1=1) _
end Binary57.Chart
