import Binary57.RootPlaneFourier
namespace Binary57.ScalarDual
open scoped BigOperators
 
theorem slope_bound {a X U : ℤ} (lo : 0≤X) (hi : X≤U) : a*X≤max a 0*U := by
  by_cases h:0≤a
  · rw [max_eq_left h]; exact mul_le_mul_of_nonneg_left hi h
  · rw [max_eq_right (le_of_not_ge h),zero_mul]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) lo

 


theorem lower_bound {X K : Type*} [Fintype X] [Fintype K]
    (signal cost price : X → ℤ) (origin upper slope : K → ℤ) (character : K → X → ℤ)
    (den : ℤ)
    (bounds : ∀ k:K,0≤origin k+(∑ x:X,character k x*signal x) ∧ origin k+(∑ x:X,character k x*signal x)≤upper k)
    (localBound : ∀ x,price x≤den*cost x+(∑ k:K,slope k*character k x)*signal x) :
    (∑ k:K,(origin k*slope k-upper k*max (slope k) 0))+(∑ x,price x)≤den*(∑ x,cost x) := by
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => localBound x)
  have row (k:K) : origin k*slope k-upper k*max (slope k) 0≤
      -(∑ x,slope k*character k x*signal x) := by
    have h := slope_bound (a:=slope k) (bounds k).1 (bounds k).2
    rw [mul_add,Finset.mul_sum] at h; simp only [←mul_assoc] at h
    linarith
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => row k)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_mul] at a
  rw [Finset.sum_comm (f:=fun x k => slope k*character k x*signal x)] at a
  rw [Finset.sum_neg_distrib] at b; omega

end Binary57.ScalarDual

namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
variable {C : BinaryCode 57} (D : Chart C 6 2)

noncomputable def layerMass (z : Word 6) := ∑ u,D.ht z u
noncomputable def halfMass (z : Word 6) (ξ : Word 2) := ∑ u, if dot ξ u=1 then D.ht z u else 0
noncomputable def loss (z : Word 6) (ξ : Word 2) := D.halfMass z ξ*(D.layerMass z-D.halfMass z ξ)

theorem scalar_signal (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val) (ub : delta C≠128)
    (z : Word 6) (ξ:Word 2) (ne:ξ≠0) : D.signedGroup (dotHom ξ) z=4*D.halfMass z ξ-2*D.layerMass z := by
  have h := D.fourier_height hk ev ub z ξ ne
  have row (u:Word 2) : D.ht z u*sign (dot ξ u)=D.ht z u-2*(if dot ξ u=1 then D.ht z u else 0) := by
    rcases Binary60.Low.bitCases (dot ξ u) with a|a <;> simp [a,sign] <;> ring
  unfold walsh at h; simp_rw [row] at h
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at h
  unfold halfMass layerMass; omega

 
theorem loss_budget (hk : rank C=8) (ev : ∀ x:C,2∣wt x.val) (hi : Function.Injective (column C))
    (ub : delta C≠128) (ξ:Word 2) (ne:ξ≠0) :
    16*(∑ z∈Finset.univ.erase 0,D.loss z ξ)=
    4*(∑ z∈Finset.univ.erase 0,(D.layerMass z)^2)-64*((D.group (dotHom ξ)).card:ℤ)+((D.group (dotHom ξ)).card:ℤ)^2 := by
  have row (z:Word 6) : 16*D.loss z ξ=4*(D.layerMass z)^2-(D.signedGroup (dotHom ξ) z)^2 := by
    rw [D.scalar_signal hk ev ub z ξ ne]; unfold loss; ring
  have eq := Finset.sum_congr (s₁:=Finset.univ.erase (0:Word 6)) rfl (fun z _ => row z)
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum,D.signed_energy hi] at eq
  omega

end Binary57.Chart
