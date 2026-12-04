import Binary57.SixGramPilot
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic Symplectic Isotropic
open Binary60.Low (mulDeg)
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem six_gram_basis : ∀ i j:Fin 6,gramEntry i j=stdPair 3 0 (unit 6 i) (unit 6 j):=by decide +kernel

noncomputable def weightedPair {V:Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (L:DualPair V) (f:V→F):DualPair V:=∑ x,(L x).smulRight (f x • L x)

theorem weighted_apply {V:Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (L:DualPair V) (f:V→F) (u v:V):weightedPair L f u v=∑ x,f x*L x u*L x v:=by
  simp only [weightedPair,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl; intro x _; ring

theorem dual_pair_ext (A B:DualPair V6) (h:∀ i j,A (unit 6 i) (unit 6 j)=B (unit 6 i) (unit 6 j)):A=B:=by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
  conv_lhs => rw [←decompose x,←decompose y]
  conv_rhs => rw [←decompose x,←decompose y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,h]

 
theorem six_gram_isometry {n} (T:V6→ₗ[F] Word n) (ev:∀ x,2∣wt (T x)) (L:DualPair V6)
    (std:∀ x y,L x y=stdPair 3 0 x y) (mat:∀ x y,dot (T x) (T y)=L x y) :
    weightedPair L (fModel T)=L := by
  have equal (x y:V6):dot (T x) (T y)=dot (model 3 0 x) (model 3 0 y):=
    (mat x y).trans ((std x y).trans (model_dot 3 0 x y).symm)
  have low:degreeLE 3 (fun x=>fModel T x-refSix x):=(same_polar T (model 3 0) ev (even_model 3 0) equal).1
  have sym (x y:V6):L x y=L y x:=(mat x y).symm.trans ((dot_comm _ _).trans (mat y x))
  have lin (v:V6):degreeLE 1 (fun x=>L v x):=by intro a b x; simp [diff,map_add]
  apply dual_pair_ext; intro i j; rw [weighted_apply]
  have zero:=degree_sum_zero (mulDeg 4 1 (mulDeg 3 1 low (lin (unit 6 i))) (lin (unit 6 j))) (by decide : 4+1<6)
  change (∑ x:V6,(fModel T x-refSix x)*L (unit 6 i) x*L (unit 6 j) x)=0 at zero
  simp only [sub_mul,Finset.sum_sub_distrib] at zero
  have eq (x:V6): fModel T x*L x (unit 6 i)*L x (unit 6 j)=fModel T x*L (unit 6 i) x*L (unit 6 j) x:=by
    rw [sym x (unit 6 i),sym x (unit 6 j)]
  simp_rw [eq]; rw [sub_eq_zero.mp zero]; simp only [std]; exact six_gram_basis i j
end Binary57.Marks
