import Binary57.FixedResidual
namespace Binary57.Cost
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

 


theorem match_labels {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq K]
    (f : I → K) (g : J → K)
    (counts : ∀ t,(Finset.univ.filter (fun i => f i=t)).card=(Finset.univ.filter (fun j => g j=t)).card) :
    ∃ e : I ≃ J,∀ i,g (e i)=f i := by
  classical
  have eq (t : K) : Fintype.card {i // f i=t}=Fintype.card {j // g j=t} := by
    simpa only [Fintype.card_subtype] using counts t
  let e (t : K) := Fintype.equivOfCardEq (eq t)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

theorem expand_check {I K : Type*} [Fintype I] [DecidableEq I] [AddCommGroup K] [Module F K]
    (P : (I → F) →ₗ[F] K) (x : I → F) :
    P x=∑ i,x i • P (Pi.single i 1) := by
  have ex : (∑ i,x i • Pi.single i (1:F))=x := by ext j; simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [←ex,map_sum]
  simp only [map_smul]

theorem identify_residual {I : Type*} [Fintype I] [DecidableEq I] (E : Submodule F (I → F))
    (dim : Module.finrank F E=7) (i : Fin 9) (P : (I → F) →ₗ[F] Word (checksR i))
    (ker : P.ker=E) (counts : ∀ t,(Finset.univ.filter (fun a => P (Pi.single a 1)=t)).card=
        (Finset.univ.filter (fun j => label i j=t)).card) :
    ∃ φ : Word 7 ≃ₗ[F] E,∀ x : Fin 128,hammingNorm (φ (unpack x.val)).val=(modelWeights i)[x.val]! := by
  classical
  obtain ⟨e,labels⟩ := match_labels _ _ counts
  apply model_equiv E i dim e
  intro x
  rw [←ker,LinearMap.mem_ker,expand_check P]
  change (∑ a,x (e a) • P (Pi.single a 1))=0 ↔ _=0
  simp_rw [←labels]
  rw [e.sum_comp (fun j => x j • label i j)]
  simp only [syndrome,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]

end Binary57.Cost
