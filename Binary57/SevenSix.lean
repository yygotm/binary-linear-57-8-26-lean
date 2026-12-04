import Binary57.SevenEval
import Binary57.FiveEvenGramModel
import Binary57.PairNormalBase
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem seven_check_not_six (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=7)
    (w:Word 7) (six:wt w=6) (ran:(D.siteEval m).range=(Binary60.dotLin w).ker)
    (empty:nonsing C=∅) : False := by
  obtain ⟨e,J,law⟩:=SevenEval.site_model D hk hd ev (by omega) m w (by omega) ran
  rw [six] at law
  let v (i:Fin 6):Word 6:=J (Isotropic.unit 6 i)
  let j:Fin 7:=(Fin.last 5).castSucc
  let Z:=D.markedAt m (e j)
  have zval:D.qBase Z=0:=D.markedAt_q m hk ev (by omega) hr empty _
  have zne:Z≠0:=D.markedAt_ne m hf hr _
  have wlaw (x:Word 6):wt (D.siteEval m (J x))=wt (SevenEval.code 6 x):=by
    rw [←law,SevenEval.wt_perm]
  have qaxis (i:Fin 6):D.qBase (v i)=1:=by
    apply D.seven_low_words m hk hd ev (by omega)
    · exact J.map_ne_zero_iff.mpr ((by decide : ∀ j:Fin 6,Isotropic.unit 6 j≠0) i)
    · change wt (D.siteEval m (J (Isotropic.unit 6 i)))≤2
      rw [wlaw]
      exact (by decide : ∀ i:Fin 6,wt (SevenEval.code 6 (Isotropic.unit 6 i))≤2) i
  have pblock (i j:Fin 5):D.quotientPair (v i.castSucc) (v j.castSucc)=if i=j then 0 else 1 := by
    by_cases h:i=j
    · subst j; rw [if_pos rfl]; exact Symplectic.alternating ev (D.word (v i.castSucc) 0)
    · have a:D.qBase (v i.castSucc+v j.castSucc)=1:=by
        change D.qBase (J (Isotropic.unit 6 i.castSucc)+J (Isotropic.unit 6 j.castSucc))=1
        rw [←map_add]
        apply D.seven_low_words m hk hd ev (by omega)
        · exact J.map_ne_zero_iff.mpr
            ((by decide : ∀ i j:Fin 5,i≠j→Isotropic.unit 6 i.castSucc+Isotropic.unit 6 j.castSucc≠0) i j h)
        · rw [wlaw]
          exact (by decide : ∀ i j:Fin 5,i≠j→wt (SevenEval.code 6 (Isotropic.unit 6 i.castSucc+Isotropic.unit 6 j.castSucc))≤2) i j h
      rw [D.base_add_symm ev,qaxis,qaxis] at a
      rw [if_neg h]
      simpa only [CharTwo.add_self_eq_zero,zero_add] using a
  have zz (i:Fin 6):D.quotientPair Z (v i)=if i=Fin.last 5 then 1 else 0:=by
    have a:=congrFun (law (Isotropic.unit 6 i)) j
    change D.siteEval m (v i) (e j)=SevenEval.code 6 (Isotropic.unit 6 i) j at a
    rw [D.markedAt_eval m hr] at a
    exact a.trans ((by decide : ∀ k:Fin 6,SevenEval.code 6 (Isotropic.unit 6 k) (Fin.last 5).castSucc=(if k=Fin.last 5 then 1 else 0)) i)
  let S:=∑ i:Fin 5,v i.castSucc
  have ss:(∑ i:Fin 5,Isotropic.unit 6 i.castSucc)≠0:=by decide +kernel
  have sn:S≠0:=by
    change (∑ i:Fin 5,J (Isotropic.unit 6 i.castSucc))≠0
    rw [←map_sum]
    exact J.map_ne_zero_iff.mpr ss
  have sblock (i:Fin 5):D.quotientPair S (v i.castSucc)=0:=by
    unfold S
    simp only [map_sum,LinearMap.sum_apply,pblock]
    exact (by decide : ∀ i:Fin 5,(∑ j:Fin 5,if j=i then (0:F) else 1)=0) i
  have axis_det (x y:Word 6) (h:∀ i:Fin 6,D.quotientPair x (v i)=D.quotientPair y (v i)):x=y:=by
    apply D.quotientPair_inj hr
    apply LinearMap.ext; intro t
    obtain ⟨w,rfl⟩:=J.surjective t
    conv_lhs => rw [←Isotropic.decompose w]
    conv_rhs => rw [←Isotropic.decompose w]
    simp only [map_sum,map_smul,v] at h ⊢
    simp only [h]
  have slast:D.quotientPair S (v (Fin.last 5))=1:=by
    rcases Binary60.Low.bitCases (D.quotientPair S (v (Fin.last 5))) with h|h
    · apply False.elim; apply sn
      apply axis_det S 0
      intro i; rw [map_zero,LinearMap.zero_apply]
      exact Fin.lastCases h sblock i
    · exact h
  have equal:S=Z:=axis_det S Z (fun i=>by
    rw [zz]
    refine Fin.lastCases ?_ (fun k=>?_) i
    · simpa only [ite_true] using slast
    · rw [sblock,if_neg (Fin.castSucc_ne_last k)])
  have sumList:S=v 0+v 1+v 2+v 3+v 4:=by
    simp only [S,Fin.sum_univ_succ,Fin.sum_univ_zero]
    change v 0+(v 1+(v 2+(v 3+(v 4+0))))=_
    abel
  have sq:D.qBase S=1:=by
    rw [sumList]
    simp only [D.base_add_symm ev,qaxis,map_add,LinearMap.add_apply,
      show (0:Fin 6)=(0:Fin 5).castSucc from rfl,show (1:Fin 6)=(1:Fin 5).castSucc from rfl,
      show (2:Fin 6)=(2:Fin 5).castSucc from rfl,show (3:Fin 6)=(3:Fin 5).castSucc from rfl,
      show (4:Fin 6)=(4:Fin 5).castSucc from rfl,pblock]
    decide
  exact zero_ne_one (zval.symm.trans (equal ▸ sq))
end Binary57.Chart
