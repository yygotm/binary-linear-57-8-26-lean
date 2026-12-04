import Binary57.EllipticNoSix
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
variable {C:BinaryCode 57}
 
theorem common_good_bound (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    {x y:C} (gx:x∈goods C) (gy:y∈goods C) (one:dot x.val y.val=1) (S:Finset C) (gs:S⊆goods C)
    (cx:∀ z∈S,dot z.val x.val=0) (cy:∀ z∈S,dot z.val y.val=0):
    3*S.card+5≤(nonsing C).card:=by
  let a (z:C):ℤ:=if dot z.val x.val=0 ∧ dot z.val y.val=0 then L z else 0
  have pos (z:C):0≤a z:=by dsimp [a]; split <;> first | exact L_nonneg hd ev _ | rfl
  have ge (z:C) (m:z∈S):3≤a z:=by
    dsimp [a]; rw [if_pos ⟨cx z m,cy z m⟩]; rcases good_L hi z (gs m) with e|e <;> omega
  have sum: (∑ _z∈S,(3:ℤ))≤∑ z∈S,a z:=Finset.sum_le_sum ge
  have extend:(∑ z∈S,a z)≤∑ z:C,a z:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _=>pos z)
  have bound:=sum.trans extend
  change _≤crossMass L x y at bound
  simp only [Finset.sum_const,nsmul_eq_mul] at bound
  rw [cross_formula hk ev hf hi ell hr x y (in_goods gx).1 (in_goods gy).1 one] at bound
  have a1:=good_L hi x gx; have a2:=good_L hi y gy; have a3:=L_nonneg hd ev (x+y)
  omega
end Binary57.Marks
