import Binary57.RecoverAux24Walsh
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary60.Low (supp addDeg constDeg)
open scoped Classical BigOperators
set_option maxHeartbeats 1700000

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem thirteen_positive_incidences (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (m:D.nConst=13) (zero:D.markSum=0) (w:mass (D.auxG 6)=40)
    (T:ExcessEvaluation D 8) (L:Submodule F (Word 6)) (Q:L→F)
    (dim:Module.finrank F L=4) (q0:Q 0=0) (gauss:(∑ u:L,sign (Q u))=4)
    (iL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=4-4*(Q p).val+
      2*((D.qBase p.val).val:ℤ)+4*D.planeMarkMass p.val)
    (oL:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.planeMarkMass p)
    (j:Fin 8) :
    let n:ℤ:=∑ u:L,if Q u=1 then ((T.eval u.val j).val:ℤ) else 0
    let active:=∃ u:L,T.eval u.val j=1
    (active→n=3+sign (1+D.auxG 6 (T.point j))) ∧
    (¬active→n=0 ∧ D.auxG 6 (T.point j)=1) := by
  dsimp only
  let f (x:Word 6):F:=1+D.auxG 6 x
  let g:=D.auxG 6
  have mg:mass f=24:=by
    have pt (x:Word 6):(f x).val+(g x).val=1:=(by decide : ∀ b:F,(1+b).val+b.val=1) _
    have v:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>pt x)
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
      show Fintype.card (Word 6)=64 by decide,mul_one] at v
    change mass f+mass g=64 at v
    change mass g=40 at w
    omega
  have complement (p:Word 6) (np:p≠0):
      D.multEval (fun y=>((f y).val:ℤ)) p+D.multEval (fun y=>((g y).val:ℤ)) p=32:=by
    unfold multEval
    rw [←Finset.sum_add_distrib]
    have r (y:Word 6):((f y).val:ℤ)*(D.quotientPair y p).val+
        ((g y).val:ℤ)*(D.quotientPair y p).val=((D.quotientPair p y).val:ℤ):=by
      rw [←add_mul]
      have e:((f y).val:ℤ)+(g y).val=1:=(by decide : ∀ b:F,((1+b).val:ℤ)+b.val=1) _
      rw [e,one_mul]
      exact congrArg (fun a:F=>(a.val:ℤ)) (dot_comm _ _)
    simp only [r]
    have s:=D.plane_orthogonal hr p
    rw [if_neg np] at s
    have ch (y:Word 6):D.pk p y=1-2*((D.quotientPair p y).val:ℤ):=
      (by decide : ∀ b:F,sign b=1-2*(b.val:ℤ)) _
    simp only [ch,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
      Finset.card_univ,show Fintype.card (Word 6)=64 by decide,mul_one] at s
    omega
  have evaluate (p:Word 6) (np:p≠0):
      D.multEval (fun y=>((g y).val:ℤ)) p+2*(wt (T.eval p):ℤ)=
      24+4*((D.qBase p).val:ℤ)+8*D.planeMarkMass p:=by
    have h:=(D.thirteen_zero_spectrum hk ev br hr hf m zero).2 p np
    rw [D.eval_decomposition hk ev br hr 6 m,←T.eval_weight] at h
    exact h
  have inL (p:L) (np:p.val≠0):
      D.multEval (fun y=>((f y).val:ℤ)) p.val=16-8*(Q p).val := by
    have h:=evaluate p.val np
    have i:=iL p np
    have c:=complement p.val np
    omega
  have outL (p:Word 6) (np:p∉L):D.multEval (fun y=>((f y).val:ℤ)) p=12:=by
    have nz:p≠0:=fun e=>np (e ▸ L.zero_mem)
    have h:=evaluate p nz
    have i:=oL p np
    have c:=complement p nz
    omega
  obtain ⟨i,o⟩:=D.aux24_recover_walsh hr L Q q0 f mg inL outL
  let p:=T.point j
  have inv:=D.aux24_signed_restriction hr f L Q i o p
  have a:=D.aux24_positive_incidence L Q dim gauss f p inv
  dsimp only at a
  constructor
  · intro e
    obtain ⟨u,one⟩:=e
    apply a.2
    intro fix
    have z: T.eval u.val j=0:=fix u
    exact one_ne_zero (one.symm.trans z)
  · intro e
    have fx:∀ u:L,D.quotientPair p u.val=0:=by
      intro u
      exact (Binary60.Low.bitCases (T.eval u.val j)).resolve_right (fun h=>e ⟨u,h⟩)
    obtain ⟨f0,n0⟩:=a.1 fx
    refine ⟨n0,?_⟩
    exact (by decide : ∀ b:F,1+b=0→b=1) _ f0

end Binary57.Chart
