import Binary57.RootPlaneMean
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C : BinaryCode 57} (D : Chart C 6 2)
def two_freq (p : Fin 57) : Word 2 := fun i => D.restriction p (Pi.single i 1)

theorem two_restrict_freq (p : Fin 57) : D.restriction p=dotHom (D.two_freq p) := by
  apply AddMonoidHom.ext; intro x
  have rep : (∑ i,Pi.single i (x i))=x := by funext j; simp [Finset.sum_apply,Pi.single_apply]
  have e := congrArg (D.restriction p) rep
  rw [map_sum] at e
  have bit (i : Fin 2) : D.restriction p (Pi.single i (x i))=x i*D.two_freq p i := by
    rcases (by decide : ∀ t:F,t=0 ∨ t=1) (x i) with a|a <;> simp [a,two_freq]
  simp_rw [bit] at e; exact e.symm

theorem two_group_freq (ξ : Word 2) : D.group (dotHom ξ)=Finset.univ.filter (fun p => D.two_freq p=ξ) := by
  ext p; simp only [group,Finset.mem_filter,Finset.mem_univ,true_and,D.two_restrict_freq]
  constructor
  · intro h; funext i
    have e := DFunLike.congr_fun h (Pi.single i 1)
    fin_cases i <;> simpa [dotHom,dot,Pi.single_apply,ite_mul] using e
  · exact congrArg _

theorem two_group_total : ∑ ξ : Word 2,(D.group (dotHom ξ)).card=57 := by
  simp only [D.two_group_freq,Finset.card_filter]; rw [Finset.sum_comm]; simp

theorem two_root_weight_sum (u : Word 2) : wt (D.word 0 u).val=
    ∑ ξ : Word 2,(D.group (dotHom ξ)).card*(dot u ξ).val := by
  simp only [wt,norm_eq_sum,D.two_group_freq,Finset.card_filter,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq]
  apply Finset.sum_congr rfl; intro p _
  rw [D.eval,map_zero,zero_add,D.two_restrict_freq,if_pos (Finset.mem_univ _)]; rfl


theorem ht_point (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val) (ub : delta C≠128) (z : Word 6) (u : Word 2) :
    4*D.ht z u=(wt (D.word z u).val:ℤ)-28+2*(D.qBase z).val := by
  rw [←D.q_descends hk ev ub z u]; exact four_height (ev _)

theorem fourier_height (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val) (ub : delta C≠128)
    (z : Word 6) (ξ : Word 2) (nz : ξ≠0) :
    2*walsh (D.ht z) ξ = -D.signedGroup (dotHom ξ) z := by
  have ne : dotHom ξ≠0 := fun h => nz ((dotHom_eq_zero _).mp h)
  have wh := D.weight_char (dotHom ξ) z
  rw [if_neg ne] at wh
  have ch := char_sum (dotHom ξ)
  rw [if_neg ne] at ch
  have point (u : Word 2) : 4*(D.ht z u*sign (dotHom ξ u)) =
      (wt (D.word z u).val:ℤ)*sign (dotHom ξ u) +
      (-28+2*((D.qBase z).val:ℤ))*sign (dotHom ξ u) := by
    linear_combination sign (dotHom ξ u)*D.ht_point hk ev ub z u
  have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _ => point u)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,ch,mul_zero,add_zero] at s
  have sym : walsh (D.ht z) ξ = ∑ u,D.ht z u*sign (dotHom ξ u) := by
    unfold walsh; exact Finset.sum_congr rfl (fun u _ => by rw [dot_comm]; rfl)
  rw [sym]; norm_num1 at wh; omega


theorem signed_energy (hi : Function.Injective (column C)) (ξ : Word 2) :
    (∑ z∈Finset.univ.erase (0:Word 6),(D.signedGroup (dotHom ξ) z)^2)=
      64*((D.group (dotHom ξ)).card:ℤ)-((D.group (dotHom ξ)).card:ℤ)^2 := by
  have e := D.signed_power hi (dotHom ξ)
  have z : D.signedGroup (dotHom ξ) 0=((D.group (dotHom ξ)).card:ℤ) := by simp [signedGroup,sign]
  have cut := Finset.sum_erase_add (Finset.univ : Finset (Word 6)) (fun x => (D.signedGroup (dotHom ξ) x)^2) (Finset.mem_univ 0)
  rw [z] at cut; norm_num1 at e; omega

theorem signed_bound (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (ub : delta C≠128) (z : Word 6) (nz : z≠0) (ξ : Word 2) (ne : ξ≠0) :
    (D.signedGroup (dotHom ξ) z)^2 ≤ 4*(∑ u,D.ht z u)^2 := by
  have eq := D.fourier_height hk ev ub z ξ ne
  let f := D.ht z
  have non (u : Word 2) : 0≤f u := height_nonneg_word hd ev _ (fun h => nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp h)))
  have lo : ∀ u : Word 2, -f u≤f u*sign (dot ξ u) := by
    intro u; rcases Binary60.Low.bitCases (dot ξ u) with h|h <;> simp [h,sign] <;> linarith [non u]
  have up : ∀ u : Word 2,f u*sign (dot ξ u)≤f u := by
    intro u; rcases Binary60.Low.bitCases (dot ξ u) with h|h <;> simp [h,sign] <;> linarith [non u]
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => lo u)
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => up u)
  rw [Finset.sum_neg_distrib] at a
  change -(∑ u,f u)≤walsh f ξ at a
  change walsh f ξ≤∑ u,f u at b
  change 2*walsh f ξ=_ at eq
  change _≤4*(∑ u,f u)^2
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0≤(∑ u,f u)+walsh f ξ by omega)]

end Binary57.Chart
