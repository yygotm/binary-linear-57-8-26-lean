import Binary57.PlaneFrequency
import Binary57.FixedResidual
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
variable {C:BinaryCode 57} (D:Chart C 6 2)
noncomputable def siteIndex {n:ℕ} (size:D.nConst=n) : Fin n ≃ D.group 0 :=
  (Fintype.equivFinOfCardEq (show Fintype.card (D.group 0)=n by rw [Fintype.card_coe]; exact size)).symm
noncomputable def siteEval {n:ℕ} (size:D.nConst=n) : Word 6 →ₗ[F] Word n :=
  LinearMap.pi (fun i=>D.phaseLin (D.siteIndex size i).val)

theorem site_weight {n:ℕ} (size:D.nConst=n) (z:Word 6) : wt (D.siteEval size z)=D.aConst z := by
  unfold wt; rw [norm_eq_sum]
  change (∑ i:Fin n,(D.phase (D.siteIndex size i).val z).val)=D.aConst z
  exact ((D.siteIndex size).sum_comp (fun i:D.group 0=>(D.phase i.val z).val)).trans
    (Finset.sum_coe_sort _ (fun i=>(D.phase i z).val))

theorem fibre_floor (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (ub:delta C≠128) (z:Word 6) (nz:z≠0) : (D.nConst:ℤ)≤2*(D.aConst z:ℤ)+1+4*(D.qBase z).val := by
  have h:=D.heights_plane hk ev ub z
  have n:=Finset.sum_nonneg (s:=Finset.univ) (fun (u:Word 2) _=>height_nonneg_word hd ev (D.word z u)
    (fun e=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp e))))
  change 0≤∑ u,D.ht z u at n; omega

theorem site_injective {n:ℕ} (m:D.nConst=n) (big:7≤n) (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) : Function.Injective (D.siteEval m) := by
  apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr; intro z eq
  by_contra ne
  have h:=D.fibre_floor hk hd ev ub z ne; have w:=D.site_weight m z
  rw [eq,show wt (0:Word n)=0 by simp [wt]] at w
  have v:=(D.qBase z).val_lt; omega

theorem seven_low_words (m:D.nConst=7) (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) (z:Word 6) (nz:z≠0) (small:wt (D.siteEval m z)≤2) :
    D.qBase z=1 := by
  have h:=D.fibre_floor hk hd ev ub z nz; rw [D.site_weight] at small
  rcases Binary60.Low.bitCases (D.qBase z) with q|q
  · rw [m,q,ZMod.val_zero] at h; omega
  · exact q

theorem kernel_anisotropic (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (ub:delta C≠128) (m:D.nConst=5) (z:Word 6) (mem:z∈D.constantMap.ker) (nz:z≠0) : D.qBase z=1 := by
  have h:=D.fibre_floor hk hd ev ub z nz
  rw [D.kernel_zero z mem,m] at h
  rcases Binary60.Low.bitCases (D.qBase z) with q|q
  · rw [q,ZMod.val_zero] at h; omega
  · exact q

theorem five_image_dims (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (ub:delta C≠128) (m:D.nConst=5) : Module.finrank F D.constantMap.range=4 ∨ Module.finrank F D.constantMap.range=5 := by
  let K:=D.constantMap.ker
  let P:=D.sectionL.comp K.subtype
  let Q:=fun x:K=>halfBit (P x).val
  have deg:degreeLE 2 Q:=by
    change degreeLE 2 ((fun x:C=>halfBit x.val) ∘ P.toAddMonoidHom)
    exact degree_precomp 2 P.toAddMonoidHom _ (halfWeight_degree C ev)
  let f:=fun x:K=>(1:F)+Q x
  have d:degreeLE 2 f:=Binary60.Low.addDeg 2 (Binary60.Low.constDeg 2 1) deg
  have zero : Q 0=0:=by simp [Q,halfBit]
  have ne:f 0≠0:=by simp [f,zero]
  have low:=minimum_mass 2 f d ⟨0,ne⟩
  have row (x:K) : (f x).val=if x=0 then 1 else 0 := by
    by_cases z:x=0
    · subst x; rw [if_pos rfl]; simp [f,zero]; decide
    · have q:Q x=1:=D.kernel_anisotropic hk hd ev ub m x.val x.property (fun a=>z (Subtype.ext a))
      rw [if_neg z]; change ((1:F)+Q x).val=0; rw [q]; decide
  simp [mass,row] at low
  rw [Module.card_eq_pow_finrank (K:=F)] at low
  have bound:Module.finrank F K≤2:=by
    by_contra! no; have g:2^3≤2^Module.finrank F K:=Nat.pow_le_pow_right (by decide) no
    change 2^Module.finrank F K≤4 at low; omega
  have dim:=D.constantMap.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at dim
  have up:=Submodule.finrank_le D.constantMap.range
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at up
  change _≤D.nConst at up; change _+Module.finrank F K=6 at dim; omega
end Binary57.Chart
