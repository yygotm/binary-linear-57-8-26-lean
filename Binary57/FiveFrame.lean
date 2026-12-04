import Binary57.EllipticChart

namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
 
def face (i : Fin 5) : Word 5 := fun j => if i=j then 0 else 1
def evenFive := Finset.univ.filter (fun x : Word 5 => 2 ∣ hammingNorm x)

theorem evenFive_card : evenFive.card=16 := by decide
theorem evenFive_decomp : ∀ x ∈ evenFive,x=0 ∨ (∃ i,x=face i) ∨
    ∃ i j : Fin 5,i≠j ∧ x=face i+face j := by decide +kernel

structure FiveFrame {C : BinaryCode 57} (D : Chart C 4 4) where
  pt : Fin 5 ≃ D.framePoints
  B : ∀ i j,D.quotientPair (pt i).val (pt j).val=face j i

theorem fiveFrame {C : BinaryCode 57} (D : Chart C 4 4) (hk : rank C=8)
    (ev : ∀ x : C,2 ∣ wt x.val) (ell : delta C=96) (dim : Module.finrank F (radical C)=4) :
    Nonempty (FiveFrame D) := by
  obtain ⟨e⟩ : Nonempty (Fin 5 ≃ D.framePoints) :=
    Fintype.card_eq.mp (by simp [D.frame_card hk ev ell])
  refine ⟨⟨e,?_⟩⟩
  intro i j; by_cases h : i=j
  · subst j
    have h := D.q_add ev (e i).val (e i).val
    have s : (e i).val+(e i).val=0 := by ext l; exact (by decide : ∀ t : F,t+t=0) _
    have q := (Finset.mem_filter.mp (Finset.mem_erase.mp (e i).property).2).2
    rw [s,D.q_zero,q] at h
    simpa [face] using h.symm
  · simpa [face,Ne.symm h] using D.frame_pair hk ev ell dim (e i).property (e j).property
      (fun eq => h (e.injective (Subtype.ext eq)))

namespace FiveFrame
variable {C : BinaryCode 57} {D : Chart C 4 4} (A : FiveFrame D)

def eval : Word 4 →ₗ[F] Word 5 := LinearMap.pi (fun i => D.quotientPair (A.pt i).val)

theorem at_point (i : Fin 5) : A.eval (A.pt i).val=face i := funext (fun j => A.B j i)

theorem eval_image : Finset.univ.image A.eval=evenFive := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases evenFive_decomp y hy with rfl|⟨i,rfl⟩|⟨i,j,_,rfl⟩
    · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,map_zero _⟩
    · exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,A.at_point i⟩
    · exact Finset.mem_image.mpr ⟨(A.pt i).val+(A.pt j).val,Finset.mem_univ _,by rw [map_add,A.at_point,A.at_point]⟩
  · rw [evenFive_card]; exact (Finset.card_image_le.trans_eq (by decide))
    
theorem eval_inj : Function.Injective A.eval := by
  have card : (Finset.univ.image A.eval).card=(Finset.univ : Finset (Word 4)).card := by
    rw [A.eval_image,evenFive_card]; decide
  intro x y eq
  exact Finset.injOn_of_card_image_eq card (Finset.mem_univ x) (Finset.mem_univ y) eq

theorem shape (z : Word 4) :
    (z=0 ∧ A.eval z=0) ∨ (∃ i,z=(A.pt i).val ∧ A.eval z=face i) ∨
    ∃ i j : Fin 5,i≠j ∧ z=(A.pt i).val+(A.pt j).val ∧ A.eval z=face i+face j := by
  have mem : A.eval z∈evenFive := A.eval_image ▸ Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
  rcases evenFive_decomp _ mem with h|⟨i,h⟩|⟨i,j,ne,h⟩
  · exact Or.inl ⟨A.eval_inj (h.trans A.eval.map_zero.symm),h⟩
  · exact Or.inr (Or.inl ⟨i,A.eval_inj (h.trans (A.at_point i).symm),h⟩)
  · right; right; exact ⟨i,j,ne,A.eval_inj (by rw [map_add,A.at_point,A.at_point,h]),h⟩

theorem increment (ev : ∀ x : C,2 ∣ wt x.val) (z : Word 4) :
    wt (A.eval z) = if z=0 then 0 else if D.q z=0 then 4 else 2 := by
  rcases A.shape z with ⟨rfl,h⟩|⟨i,rfl,h⟩|⟨i,j,ne,rfl,h⟩
  · simp [h,wt]
  · obtain ⟨nz,mem⟩ := Finset.mem_erase.mp (A.pt i).property
    have q := (Finset.mem_filter.mp mem).2
    rw [h,if_neg nz,if_pos q]
    exact (by decide : ∀ i,wt (face i)=4) _
  · have qi := (Finset.mem_filter.mp (Finset.mem_erase.mp (A.pt i).property).2).2
    have qj := (Finset.mem_filter.mp (Finset.mem_erase.mp (A.pt j).property).2).2
    have one : D.q ((A.pt i).val+(A.pt j).val)=1 := by
      rw [D.q_add ev,qi,qj,A.B]; simp [face,ne]
    have nz : (A.pt i).val+(A.pt j).val≠0 := by intro eq; rw [eq,D.q_zero] at one; exact zero_ne_one one
    rw [h,if_neg nz,one,if_neg one_ne_zero]
    exact (by decide : ∀ i j : Fin 5,i≠j → wt (face i+face j)=2) i j ne

end FiveFrame
end Binary57
