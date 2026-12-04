import Binary57.Polarization
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (supp mem_supp card_supp bitCases mulDeg addDeg constDeg coordDeg)
open scoped BigOperators Classical

theorem degree_sum_zero {m d : ℕ} {f : Word m → F} (hd : degreeLE d f) (lt : d<m) :
    ∑ x, f x=0 := by
  obtain ⟨A,de,eq⟩ := anf_of_degree hd
  simp_rw [eq]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s hs
  have div : 2 ∣ mass (mono s) := by
    rw [mono_mass]; exact dvd_pow_self 2 (by have := de s hs; omega)
  have cast := (ZMod.natCast_eq_zero_iff (mass (mono s)) 2).mpr div
  simpa only [mass,Nat.cast_sum,ZMod.natCast_zmod_val] using cast

theorem support_even {m d} {f : Word m → F} (hd : degreeLE d f) (lt : d<m) :
    2 ∣ (supp f).card := by
  rw [card_supp]
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  simpa only [mass,Nat.cast_sum,ZMod.natCast_zmod_val] using degree_sum_zero hd lt

theorem support_sum {m d} {f : Word m → F} (hd : degreeLE d f) (lt : d+1<m) :
    ∑ x ∈ supp f,x = 0 := by
  funext i
  have h := degree_sum_zero (mulDeg d 1 hd (coordDeg i)) lt
  change ∑ x,f x*x i=0 at h
  simp only [supp,Finset.sum_apply,Finset.sum_filter,Pi.zero_apply]
  convert h using 1
  apply Finset.sum_congr rfl
  intro x _
  rcases bitCases (f x) with h|h <;> simp [h]

def layerBit {C : BinaryCode 57} (e : M ≃ₗ[F] C) (s : F) (x : M) : F :=
  heightParity (e x).val*(half e x+(1+s))

theorem layer_indicator {C : BinaryCode 57} (e : M ≃ₗ[F] C) (s : F) (x : M) :
    layerBit e s x ≠ 0 ↔ heightParity (e x).val=1 ∧ half e x=s :=
  (by decide : ∀ h q s : F,h*(q+(1+s))≠0 ↔ h=1 ∧ q=s) _ _ _

theorem layer_degree {C : BinaryCode 57} (e : M ≃ₗ[F] C) (ev : ∀ x : C,2 ∣ wt x.val)
    (s : F) : degreeLE 6 (layerBit e s) := by
  have h4 := degree_precomp 4 e.toLinearMap.toAddMonoidHom _ (height_degree ev)
  exact mulDeg 4 2 h4 (addDeg 2 (half_degree e ev) (constDeg 2 (1+s)))

theorem layer_support {C : BinaryCode 57} (e : M ≃ₗ[F] C) (ev : ∀ x : C,2 ∣ wt x.val) (s : F) :
    2 ∣ (supp (layerBit e s)).card ∧ (∑ x ∈ supp (layerBit e s), x)=0 :=
  ⟨support_even (layer_degree e ev s) (by decide),support_sum (layer_degree e ev s) (by decide)⟩

end Binary57
