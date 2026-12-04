import Binary57.CostResidual
import Binary57.FrameMultiplicity
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

 

theorem allOne_seven {I : Type*} [Fintype I] [DecidableEq I] (E : Submodule F (I → F))
    (size : Fintype.card I=7) (dim : Module.finrank F E=4) (dist : ∀ x∈E,x≠0 → 3≤hammingNorm x) :
    (fun _ : I => (1:F))∈E := by
  have codim : Module.finrank F ((I → F) ⧸ E)=3 := by
    have e := Submodule.finrank_quotient_add_finrank E
    rw [Module.finrank_fintype_fun_eq_card,size,dim] at e; omega
  let H := checkMap E codim
  let col (i : I) := H (Pi.single i 1)
  have inj : Function.Injective col := check_column_distinct codim dist
  have nz (i) : col i≠0 := check_column_nonzero codim (fun x hx ne => (show 2≤3 by decide).trans (dist x hx ne)) i
  have pts : Finset.univ.image col=Finset.univ.erase 0 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; simp [nz]
    · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,size]; decide
  have all : ∑ i : I,col i=0 := by
    rw [← Finset.sum_image (f:=fun x => x) (fun i _ j _ e => inj e),pts]
    decide
  have x : (fun _ : I => (1:F))=∑ i : I,Pi.single i 1 := by funext j; simp [Finset.sum_apply,Pi.single_apply]
  rw [←check_ker E codim,LinearMap.mem_ker,x,map_sum]; exact all

theorem far_seven {I : Type*} [Fintype I] [DecidableEq I] (E : Submodule F (I → F))
    (size : Fintype.card I=7) (dim : Module.finrank F E=4) (dist : ∀ x∈E,x≠0 → 3≤hammingNorm x)
    {x} (hx : x∈E) (far : 5≤hammingNorm x) : ∀ i,x i=1 := by
  let y : I → F := fun i => 1+x i
  have mem : y∈E := E.add_mem (allOne_seven E size dim dist) hx
  have total : hammingNorm x+hammingNorm y=7 := by
    rw [hammingNorm,hammingNorm,Finset.card_filter,Finset.card_filter,← Finset.sum_add_distrib]
    have bit (i : I) : (if x i≠0 then 1 else 0)+(if y i≠0 then 1 else 0)=(1:ℕ) :=
      (by decide : ∀ t : F,(if t≠0 then 1 else 0)+(if 1+t≠0 then 1 else 0)=(1:ℕ)) _
    simp_rw [bit]; simp [size]
  have z : y=0 := by by_contra h; have := dist y mem h; omega
  intro i; exact (by decide : ∀ t : F,1+t=0 → t=1) _ (congrFun z i)

end Binary57
