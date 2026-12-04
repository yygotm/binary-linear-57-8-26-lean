import Binary57.FiveEvenGramModel
import Binary57.FiveRankFourModel
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks FiveRankFour ScalarLinear
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
variable {C:BinaryCode 57} (D:Chart C 6 2) (m:D.nConst=5)

def cutFront (x:Word 6):Word 4:=fun i=>x (i.castAdd 2)
def cutRear (x:Word 6):Word 2:=fun i=>x (Fin.natAdd 4 i)
def snoc4 (x:Word 4):Word 5:=Fin.snoc x 0

noncomputable def cutCoeffs (e:Equiv.Perm (Fin 5)) (x:Word 6):Word 5 :=
  fun i => snoc4 (cutFront x) (e.symm i)
noncomputable def frameSum (e:Equiv.Perm (Fin 5)) : Word 6→ₗ[F] Word 6 where
  toFun x := D.fiveSpan m (cutCoeffs e x)
  map_add' x y := by
    rw [←map_add]; congr 1
    funext j
    simp only [cutCoeffs,snoc4,Pi.add_apply]
    generalize e.symm j=k
    exact Fin.lastCases (by simp only [Fin.snoc_last,zero_add]) (fun i=>by simp only [Fin.snoc_castSucc,cutFront,Pi.add_apply]) k
  map_smul' b x := by
    rcases Binary60.Low.bitCases b with rfl|rfl
    · rw [RingHom.id_apply,zero_smul,zero_smul]
      have p:cutCoeffs e 0=0:=by
        funext i
        exact (by decide : ∀ j:Fin 5,snoc4 (cutFront 0) j=0) (e.symm i)
      rw [p,map_zero]
    · simp

private def rearL : Word 6→ₗ[F] Word 2 := LinearMap.pi fun i=>LinearMap.proj (Fin.natAdd 4 i)

noncomputable def frameEncode (e:Equiv.Perm (Fin 5)) (J:Word 2≃ₗ[F] D.constantMap.ker) :
    Word 6→ₗ[F] Word 6 := D.frameSum m e+D.constantMap.ker.subtype.comp (J.toLinearMap.comp rearL)

theorem frameEncode_inj (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (ub:delta C≠128) (hr:Module.finrank F (radical C)=2) (even:∀ y,2∣D.aConst y)
    (e:Equiv.Perm (Fin 5)) (J:Word 2≃ₗ[F] D.constantMap.ker) :
    Function.Injective (D.frameEncode m e J) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change D.fiveSpan m (cutCoeffs e x)+(J (cutRear x)).val=0 at hx
  have same:D.fiveSpan m (cutCoeffs e x)=(J (cutRear x)).val := (add_eq_zero_iff_eq _ _).mp hx
  have span0 : cutCoeffs e x=0 := by
    apply (D.five_gram_kernel m hk hd ev ub hr even (cutCoeffs e x) ?_).resolve_right
    · intro a
      have eq:=congrFun a (e (Fin.last 4))
      simp only [cutCoeffs,Equiv.symm_apply_apply,snoc4,Fin.snoc_last] at eq
      exact zero_ne_one eq
    · intro i
      rw [same,←D.markedAt_eval m hr]
      have p:(J (cutRear x)).val∈(D.siteEval m).ker:= (D.site_kernel m).symm ▸ (J (cutRear x)).property
      exact congrFun (LinearMap.mem_ker.mp p) i
  have tail0 :cutRear x=0 := by
    apply J.injective
    apply Subtype.ext
    rw [←same,span0,map_zero,map_zero]
    rfl
  funext i
  refine Fin.addCases (m:=4) (n:=2) (fun j=>?_) (fun j=>?_) i
  · have h:=congrFun span0 (e j.castSucc)
    simpa only [cutCoeffs,Equiv.symm_apply_apply,snoc4,Fin.snoc_castSucc,cutFront,Pi.zero_apply] using h
  · exact congrFun tail0 j

theorem frame_image_front (e:Equiv.Perm (Fin 5)) (J:Word 2≃ₗ[F] D.constantMap.ker) (i:Fin 4) :
    D.frameEncode m e J (Isotropic.unit 6 (i.castAdd 2))=D.markedAt m (e i.castSucc) := by
  have tail:cutRear (Isotropic.unit 6 (i.castAdd 2))=0:=(by decide : ∀ i:Fin 4,cutRear (Isotropic.unit 6 (i.castAdd 2))=0) i
  have begin:cutCoeffs e (Isotropic.unit 6 (i.castAdd 2))=Isotropic.unit 5 (e i.castSucc) := by
    funext j; obtain ⟨j,rfl⟩:=e.surjective j
    simp only [cutCoeffs,Equiv.symm_apply_apply]
    have a:(snoc4 (cutFront (Isotropic.unit 6 (i.castAdd 2)))) j=Isotropic.unit 5 i.castSucc j :=
      (by decide : ∀ i:Fin 4,∀ j:Fin 5,(snoc4 (cutFront (Isotropic.unit 6 (i.castAdd 2)))) j=Isotropic.unit 5 i.castSucc j) i j
    rw [a]
    simp [Isotropic.unit,Pi.single_apply]
  change D.fiveSpan m (cutCoeffs e (Isotropic.unit 6 (i.castAdd 2))) +
    (J (cutRear (Isotropic.unit 6 (i.castAdd 2)))).val=_
  rw [begin,tail,map_zero,Submodule.coe_zero,add_zero]
  simp [fiveSpan,LinearMap.smulRight_apply,Isotropic.unit,Pi.single_apply,ite_smul]

theorem frame_image_rear (e:Equiv.Perm (Fin 5)) (J:Word 2≃ₗ[F] D.constantMap.ker) (i:Fin 2) :
    D.frameEncode m e J (Isotropic.unit 6 (Fin.natAdd 4 i))=(J (Isotropic.unit 2 i)).val := by
  have tail:cutRear (Isotropic.unit 6 (Fin.natAdd 4 i))=Isotropic.unit 2 i:=
    (by decide : ∀ i:Fin 2,cutRear (Isotropic.unit 6 (Fin.natAdd 4 i))=Isotropic.unit 2 i) i
  have front:cutFront (Isotropic.unit 6 (Fin.natAdd 4 i))=0 :=
    (by decide : ∀ i:Fin 2,cutFront (Isotropic.unit 6 (Fin.natAdd 4 i))=0) i
  have begin:cutCoeffs e (Isotropic.unit 6 (Fin.natAdd 4 i))=0:=by
    funext j; simp only [cutCoeffs,front]
    exact (by decide : ∀ j:Fin 5,(snoc4 0) j=0) (e.symm j)
  change D.fiveSpan m (cutCoeffs e (Isotropic.unit 6 (Fin.natAdd 4 i)))+
    (J (cutRear (Isotropic.unit 6 (Fin.natAdd 4 i)))).val=_
  rw [begin,tail,map_zero,zero_add]
end Binary57.Chart
