import Binary57.SupportRanks
namespace Binary57.Symplectic
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (supp mem_supp)
open scoped BigOperators Classical
set_option maxRecDepth 8192

theorem gram_action (f : M → F) (u : M) (j : Fin 8) :
    ∑ i,u i*layerGram f i j=∑ x∈supp f,dot u x*x j := by
  simp_rw [gram_set,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun x _ => by simp only [dot,Finset.sum_mul,mul_assoc])

theorem gram8_lower (f : M → F) (d : degreeLE 6 f)
    (matrix : ∀ i j,layerGram f i j=Cost.fieldBit (targetGram 4 i j)) : 10≤(supp f).card := by
  let S := supp f
  let L : M →ₗ[F] (S → F) := LinearMap.pi (fun x => Binary60.dotLin x.val)
  have nondeg : ∀ u : M,(∀ j : Fin 8,(∑ i,u i*Cost.fieldBit (targetGram 4 i j))=0) → u=0 := by decide +kernel
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr; intro u hu
    apply nondeg; intro j; simp_rw [←matrix]
    rw [gram_action]; apply Finset.sum_eq_zero
    intro x hx; have ex : dot u x=0 := congrFun hu ⟨x,hx⟩
    rw [ex,zero_mul]
  have span := LinearMap.finrank_range_of_inj inj
  rw [Module.finrank_fin_fun] at span
  have ambient := Submodule.finrank_le L.range
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at ambient
  have ev := support_even d (by decide)
  have sum := support_sum d (by decide)
  change 2∣S.card at ev; change 10≤S.card
  by_contra! small
  have eight : S.card=8 := by omega
  have surj : Function.Surjective L := by
    apply LinearMap.range_eq_top.mp; apply Submodule.eq_top_of_finrank_eq
    rw [span,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,eight]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  let p : S := ⟨x,hx⟩
  obtain ⟨u,h⟩ := surj (Pi.single p 1)
  have zero : (∑ t : S,L u t)=0 := by
    change (∑ t : S,dot u t.val)=0
    rw [Finset.sum_coe_sort S (fun t : M => dot u t)]
    let ℓ := dotHom u
    have act (t : M) : dot u t=ℓ t := dot_comm u t
    calc
      _ = ∑ x∈S,ℓ x := Finset.sum_congr rfl (fun t _ => act t)
      _ = ℓ (∑ x∈S,x) := (map_sum ℓ _ _).symm
      _ = 0 := by rw [show (∑ x∈S,x)=0 from sum,map_zero]
  rw [h] at zero
  simpa [Pi.single_apply] using zero

theorem gram6_lower (f : M → F) (d : degreeLE 6 f)
    (matrix : ∀ i j,layerGram f i j=Cost.fieldBit (targetGram 3 i j)) : 4≤(supp f).card := by
  apply card_four _ _ (support_even d (by decide)) (support_sum d (by decide))
  apply Finset.nonempty_iff_ne_empty.mpr; intro e
  have g := matrix 6 7
  rw [gram_set,e,Finset.sum_empty] at g
  exact (by decide : ¬(0:F)=Cost.fieldBit (targetGram 3 6 7)) g

end Binary57.Symplectic
