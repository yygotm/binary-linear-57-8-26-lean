import Binary57.GraphSpectrum
import Binary57.GoodSet
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C:BinaryCode 57}
noncomputable def orderedEdges (S:Finset C) : ℕ := ∑ x∈S,(neighbors S x).card

theorem signed_row (ev:∀ x:C,2∣wt x.val) (S:Finset C) (x:C) (m:x∈S) :
    ∑ y∈S,K x y=2*((neighbors S x).card:ℤ)+2-(S.card:ℤ) := by
  let H := S.filter (fun y => dot x.val y.val=0)
  have hx : x∈H := Finset.mem_filter.mpr ⟨m,Symplectic.alternating ev x⟩
  have eq : H.erase x=neighbors S x := by ext y; simp [H,neighbors,and_comm,and_left_comm,and_assoc]
  have count := Finset.card_erase_add_one hx
  rw [eq] at count
  have z (y:C) : K x y=2*(if dot x.val y.val=0 then (1:ℤ) else 0)-1 := by
    by_cases h:dot x.val y.val=0 <;> simp [K,sign,h]
  simp only [z,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole,Finset.sum_const, nsmul_eq_mul,mul_one]
  change 2*(H.card:ℤ)-_=_; omega

theorem edge_floor (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=0)
    (S:Finset C) (good:∀ x∈S,GoodWord x) :
    (S.card:ℤ)*((S.card:ℤ)-10)≤2*(orderedEdges S:ℤ) := by
  obtain ⟨e⟩ : Nonempty (M ≃ₗ[F] C) := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hk.symm)
  obtain ⟨h,rep⟩:=support_vector e ev hr
  have aff:=affine_floor hk ev hr S h (fun x m => (rep x).trans (good_on_half hk ev hr e x (good _ m)))
  rw [Finset.sum_congr rfl (fun x m => signed_row ev S x m)] at aff
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at aff
  unfold orderedEdges; rw [Nat.cast_sum]; linarith

theorem graph_small (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=0)
    (S:Finset C) (good:∀ x∈S,GoodWord x) (deg:∀ x∈S,(neighbors S x).card≤6) : S.card≤22 := by
  have bound := Finset.sum_le_sum (s:=S) deg
  change orderedEdges S≤∑ _x∈S,6 at bound
  simp only [Finset.sum_const,nsmul_eq_mul] at bound
  have floor:=edge_floor hk ev hr S good
  by_contra! bad
  have a : (23:ℤ)≤(S.card:ℤ) := by omega
  have b : (orderedEdges S:ℤ)≤(S.card:ℤ)*6 := by exact_mod_cast bound
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (show (0:ℤ)≤(S.card:ℤ) by positivity)]
end Binary57.Marks
