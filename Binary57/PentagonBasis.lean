import Binary57.PentagonGram
import Binary57.PairwiseOneEval
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {C:BinaryCode 57} (D:Chart C 6 2) (m:D.nConst=5)

private def appendFive (z:Fin 5→Word 6) (y:Word 6):Fin 6→Word 6 := Fin.snoc z y
private theorem comb_unit {n:ℕ} (z:Fin n→Word 6) (i:Fin n) :
    combinePoints z (Isotropic.unit n i)=z i := by
  rw [combine_eq]
  simp [Isotropic.unit,Pi.single_apply,ite_smul]

 
theorem pentagon_basis (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (onto:Function.Surjective (D.siteEval m)) :
    ∃ (e:Equiv.Perm (Fin 5)) (J:Word 6≃ₗ[F] Word 6),
      (∀ i:Fin 5,J (Isotropic.unit 6 i.castSucc)=D.markedAt m (e i)) ∧
      (∀ i:Fin 5,D.quotientPair (D.markedAt m (e i)) (J (Isotropic.unit 6 (Fin.last 5)))=if i=0 then 1 else 0) ∧
      D.qBase (J (Isotropic.unit 6 (Fin.last 5)))=1 ∧
      ∀ a b,D.quotientPair (D.markedAt m (e a)) (D.markedAt m (e b))=
          FiveAbstractGraph.entry (FiveAbstractGraph.candidate 2) a b := by
  obtain ⟨e,gram⟩:=D.pentagon_gram m hk hd ev br hr empty onto
  let z (i:Fin 5):Word 6:=D.markedAt m (e i)
  obtain ⟨y,hy⟩:=onto (Isotropic.unit 5 (e 0))
  have py (i:Fin 5):D.quotientPair (z i) y=if i=0 then 1 else 0 := by
    change D.quotientPair (D.markedAt m (e i)) y=_
    rw [←D.markedAt_eval m hr,hy]
    simp [Isotropic.unit,Pi.single_apply]
  have qy := D.nonsingular_unit hk hd ev (by omega) m y (by
    rw [hy]; exact (by decide : ∀ i:Fin 5,wt (Isotropic.unit 5 i)=1) (e 0))
  let T:=combinePoints (appendFive z y)
  have split (x:Word 6):T x=combinePoints z (fun i:Fin 5=>x i.castSucc)+x (Fin.last 5) • y:=by
    change combinePoints (appendFive z y) x=_
    rw [combine_eq,combine_eq,Fin.sum_univ_castSucc]
    simp only [appendFive,Fin.snoc_castSucc,Fin.snoc_last]
  obtain ⟨_,ms,qs⟩:=D.five_full_sum hk hd ev br hr m onto
  have sumZ:(∑ i,z i)=D.markSum:=(Equiv.sum_comp e (D.markedAt m)).trans (D.markedAt_sum m)
  have sy:D.quotientPair D.markSum y=1:=by
    rw [←sumZ,map_sum,LinearMap.sum_apply]
    simp only [py,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have sz (i:Fin 5):D.quotientPair D.markSum (z i)=0:=by
    have w:D.markSum∈(D.siteEval m).ker:=(D.site_kernel m).symm ▸ ms
    have t:(D.siteEval m D.markSum)=0:=w
    have a:=congrFun t (e i)
    rw [D.markedAt_eval m hr] at a
    exact (dot_comm _ _).trans a
  have inject:Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    intro x tx
    have zero:T x=0:=tx
    have b:=congrArg (fun a:Word 6=>D.quotientPair D.markSum a) zero
    rw [split,map_add,map_smul,sy,map_zero,smul_eq_mul,mul_one] at b
    have H:D.quotientPair D.markSum (combinePoints z (fun i:Fin 5=>x i.castSucc))=0:=by
      rw [combine_eq,map_sum]
      simp only [map_smul,sz,smul_zero,Finset.sum_const_zero]
    rw [H,zero_add] at b
    change x (Fin.last 5)=0 at b
    have fr:combinePoints z (fun i:Fin 5=>x i.castSucc)=0:=by
      rw [split,b,zero_smul,add_zero] at zero; exact zero
    let u:Word 5:=fun i=>x (e.symm i).castSucc
    have f:D.fiveSpan m u=0:=by
      simp only [fiveSpan,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
      rw [←Equiv.sum_comp e (fun i:Fin 5=>u i • D.markedAt m i)]
      have eq (i:Fin 5):u (e i)=x i.castSucc:=by simp [u]
      simp only [eq]
      rw [combine_eq] at fr; exact fr
    have u0:u=0:=(D.five_full_span_inj m hr onto) (f.trans (map_zero _).symm)
    funext i
    refine Fin.lastCases b (fun j=>?_) i
    have p:=congrFun u0 (e j)
    simpa only [u,Equiv.symm_apply_apply,Pi.zero_apply] using p
  let J:Word 6≃ₗ[F] Word 6:=LinearEquiv.ofBijective T ⟨inject,LinearMap.surjective_of_injective inject⟩
  have front (i:Fin 5):J (Isotropic.unit 6 i.castSucc)=z i :=
    (comb_unit (appendFive z y) i.castSucc).trans (by simp [appendFive])
  have last:J (Isotropic.unit 6 (Fin.last 5))=y:=
    (comb_unit (appendFive z y) (Fin.last 5)).trans (by change Fin.snoc (α:=fun _:Fin 6=>Word 6) z y (Fin.last 5)=y; rw [Fin.snoc_last])
  exact ⟨e,J,front,fun i=>by rw [last]; exact py i,by rw [last]; exact qy,gram⟩
end Binary57.Chart
