import Binary57.SevenWeightCap
import Binary57.FiveSingularLift
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57} (D:Chart C 6 2)

 
theorem seven_check (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=7) :
    ∃ w:Word 7,3≤wt w ∧ (D.siteEval m).range=(Binary60.dotLin w).ker := by
  let T:=D.siteEval m
  have inject:=D.site_injective m (by decide) hk hd ev (by omega)
  have dim:Module.finrank F T.range=6:=by rw [LinearMap.finrank_range_of_inj inject,Module.finrank_fin_fun]
  obtain ⟨l,nl,van⟩:=vanishing_check T.range (by omega)
  let w:Word 7:=fun j=>l (Isotropic.unit 7 j)
  have line (v:Word 7):l v=dot v w:=by
    conv_lhs => rw [←Isotropic.decompose v]
    simp only [map_sum,map_smul,smul_eq_mul,dot,w]
  have l_eq:l=Binary60.dotLin w:=by apply LinearMap.ext; exact line
  have ker:T.range=l.ker:=by
    apply Submodule.eq_of_le_of_finrank_eq (fun v hv=>van v hv)
    have d:=Module.Dual.finrank_ker_add_one_of_ne_zero nl
    rw [Module.finrank_fin_fun] at d
    omega
  refine ⟨w,?_,ker.trans (congrArg LinearMap.ker l_eq)⟩
  have point (j:Fin 7) (y:Word 6) : T y j=D.phase (D.siteIndex m j).val y := rfl
  have good (j:Fin 7) : marked C (D.siteIndex m j).val := by
    have m':(D.siteIndex m j).val∈selected C:=by rw [marked_group D hr]; exact (D.siteIndex m j).property
    exact (Finset.mem_filter.mp m').2
  have ne:w≠0:=by intro z; apply nl; apply LinearMap.ext; intro x; rw [line,z]; simp [dot]
  by_contra! small
  have tab:∀ v:Word 7,v≠0→wt v<3→
      (∃ i:Fin 7,v=Isotropic.unit 7 i) ∨
      (∃ i j:Fin 7,i≠j ∧ v=Isotropic.unit 7 i+Isotropic.unit 7 j) := by decide +kernel
  have dep (y:Word 6):dot (T y) w=0:=(line (T y)).symm.trans (van _ ⟨y,rfl⟩)
  have axis (v:Word 7) (j:Fin 7):dot v (Isotropic.unit 7 j)=v j:=by
    simp [dot,Isotropic.unit,Pi.single_apply,mul_ite]
  rcases tab w ne small with ⟨j,eq⟩|⟨j,k,jk,eq⟩
  · have ph:D.phase (D.siteIndex m j).val=0 := by
      apply AddMonoidHom.ext; intro y
      rw [←point]; have h:=dep y; rw [eq,axis] at h; exact h
    have n:=D.frequency_ne hf _ (good j)
    apply n
    apply D.quotientPair_inj hr
    apply LinearMap.ext; intro y
    rw [←D.phase_frequency _ (good j),ph]
    simp
  · have ph:D.phase (D.siteIndex m j).val=D.phase (D.siteIndex m k).val := by
      apply AddMonoidHom.ext; intro y
      rw [←point,←point]
      have h:=dep y; rw [eq,dot_add_right,axis,axis] at h
      exact (by decide : ∀ a b:F,a+b=0→a=b) _ _ h
    have eq':(D.siteIndex m j).val=(D.siteIndex m k).val:=D.phase_inj hi 0 (D.siteIndex m j).property (D.siteIndex m k).property ph
    exact jk ((D.siteIndex m).injective (Subtype.ext eq'))
end Binary57.Chart
