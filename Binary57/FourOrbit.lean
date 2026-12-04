import Binary57.CostResidual
import Binary57.MaskMeaning
import Mathlib.LinearAlgebra.Isomorphisms
namespace Binary57.Cost
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

def combination {k m} (a : Fin k → Word m) : Word k →ₗ[F] Word m :=
  ∑ i : Fin k,(LinearMap.proj (R:=F) (φ:=fun _ : Fin k => F) i).smulRight (a i)

theorem combination_at {k m} (a : Fin k → Word m) (x : Word k) :
    combination a x=∑ i : Fin k,x i • a i := by simp [combination,LinearMap.sum_apply]
theorem combination_unit {k m} (a : Fin k → Word m) (i : Fin k) : combination a (Pi.single i 1)=a i := by
  simp [combination_at,Pi.single_apply,ite_smul]

theorem extend_image {k m} (A B : Word k →ₗ[F] Word m) (ker : A.ker=B.ker) :
    ∃ T : Word m ≃ₗ[F] Word m,∀ x,T (A x)=B x := by
  let S := A.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ ker).trans B.quotKerEquivRange)
  obtain ⟨P,p⟩ := A.range.exists_isCompl
  obtain ⟨Q,q⟩ := B.range.exists_isCompl
  let e := Submodule.prodEquivOfIsCompl _ _ p
  let f := Submodule.prodEquivOfIsCompl _ _ q
  have ed := e.finrank_eq
  have fd := f.finrank_eq
  rw [Module.finrank_prod] at ed fd
  have sd := S.finrank_eq
  change Module.finrank F A.range=Module.finrank F B.range at sd
  obtain ⟨U⟩ : Nonempty (P ≃ₗ[F] Q) := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by omega)
  refine ⟨e.symm.trans ((S.prodCongr U).trans f),fun x => ?_⟩
  let a : A.range := A.rangeRestrict x
  have ea : e.symm (A x)=(a,0) := Submodule.prodEquivOfIsCompl_symm_apply_left _ _ p a
  have sa : S a=B.rangeRestrict x := by
    change B.quotKerEquivRange ((Submodule.quotEquivOfEq _ _ ker) (A.quotKerEquivRange.symm (A.rangeRestrict x)))=_
    rw [show A.quotKerEquivRange.symm (A.rangeRestrict x)=A.ker.mkQ x from
      A.quotKerEquivRange.symm_apply_eq.mpr (Subtype.ext (A.quotKerEquivRange_apply_mk x).symm)]; rfl
  change f ((S.prodCongr U) (e.symm (A x)))=B x
  rw [ea]; change (S a).val+(U 0).val=B x; rw [sa,map_zero]; simp

def missingLabel (i : Fin 3) (p : Fin 4) : Word 4 :=
  unpack ((![![1,2,4,8],![1,2,3,4],![1,2,4,7]] : Fin 3 → Fin 4 → Nat) i p)

def kernelTriple : Word 4 := ![1,1,1,0]
def kernelAll : Word 4 := fun _ => 1
def standardRoot (i : Fin 3) : Word 4 := ![0,kernelTriple,kernelAll] i

theorem omitted_kernel : ∀ (i : Fin 3) (x : Word 4),combination (missingLabel i) x=0 ↔
    x=0 ∨ x=standardRoot i := by decide +kernel

def permCoeff (e : Fin 4 ≃ Fin 4) : Word 4 ≃ₗ[F] Word 4 where
  toFun x i := x (e i)
  invFun x i := x (e.symm i)
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

 

theorem omitted_orbit (a : Fin 4 → Word 4) (inj : Function.Injective a) (nz : ∀ i,a i≠0) :
    ∃ i : Fin 3,∃ T : Word 4 ≃ₗ[F] Word 4,∀ p,∃ j,T (a p)=missingLabel i j := by
  let L := combination a
  have bound (x : Word 4) (hx : L x=0) (ne : x≠0) : 3≤wt x := by
    by_contra! small
    obtain ⟨i,e⟩|⟨i,j,ij,e⟩ :=
      (by decide +kernel : ∀ x : Word 4,x≠0 → wt x<3 → (∃ i,x=Pi.single i 1) ∨
        ∃ i j : Fin 4,i≠j ∧ x=Pi.single i 1+Pi.single j 1) x ne small
    · rw [e,show L (Pi.single i 1)=a i from combination_unit a i] at hx; exact nz i hx
    · rw [e,map_add,show L (Pi.single i 1)=a i from combination_unit a i,
        show L (Pi.single j 1)=a j from combination_unit a j] at hx
      exact ij (inj ((add_eq_zero_iff_eq _ _).mp hx))
  have shape : ∃ i : Fin 3,∃ π : Fin 4 ≃ Fin 4,∀ x,L x=0 ↔ permCoeff π x=0 ∨ permCoeff π x=standardRoot i := by
    by_cases z : ∀ x,L x=0 → x=0
    · exact ⟨0,Equiv.refl _,fun x => ⟨fun hx => Or.inl (z x hx),fun h => by
        change x=0 ∨ x=0 at h; rw [h.elim id id,map_zero]⟩⟩
    push_neg at z; obtain ⟨v,hv,vn⟩ := z
    have le := bound v hv vn
    obtain ⟨i,p,form⟩ :=
      (by decide +kernel : ∀ x : Word 4,3≤wt x → ∃ i : Fin 3,∃ p : Fin 4,
        permCoeff (Equiv.swap p 3) x=standardRoot i) v le
    let π := Equiv.swap p 3
    refine ⟨i,π,fun x => ?_⟩
    constructor
    · intro hx; by_cases zero : x=0
      · left; rw [zero,map_zero]
      · right; suffices x=v by rw [this]; exact form
        by_contra diff
        have sum := bound (x+v) (by rw [map_add,hx,hv,add_zero]) (fun e => diff ((add_eq_zero_iff_eq _ _).mp e))
        exact (by decide +kernel : ∀ x v : Word 4,x≠v → 3≤wt x → 3≤wt v → ¬3≤wt (x+v)) _ _ diff (bound x hx zero) le sum
    · rintro (h|h)
      · rw [(permCoeff π).map_eq_zero_iff.mp h,map_zero]
      · have e := (permCoeff π).injective (h.trans form.symm); rw [e,hv]
  obtain ⟨i,π,key⟩ := shape
  let P := (combination (missingLabel i)).comp (permCoeff π).toLinearMap
  have kernel : L.ker=P.ker := by ext x; exact (key x).trans (omitted_kernel i _).symm
  obtain ⟨T,h⟩ := extend_image L P kernel
  refine ⟨i,T,fun p => ⟨π.symm p,?_⟩⟩
  have single : permCoeff π (Pi.single p (1:F))=Pi.single (π.symm p) 1 := by
    ext j; simp only [permCoeff,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply]
    simp only [Equiv.apply_eq_iff_eq_symm_apply]
  have e := h (Pi.single p 1)
  change T (combination a (Pi.single p 1))=combination (missingLabel i) (permCoeff π (Pi.single p 1)) at e
  simpa only [single,combination_unit] using e
end Binary57.Cost
