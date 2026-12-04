import Binary57.EllipticDistribution
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C:BinaryCode 57}
theorem transform_shift (g:C→ℤ) (c x:C) : transform (fun y=>g (y+c)) x=K x c*transform g x := by
  have inv:K x c*K x c=1:=by unfold K sign; split <;> decide
  let J (y:C):=g y*K x y
  have row (y:C) : g (y+c)*K x y=K x c*J (y+c):=by
    dsimp [J]; rw [kernel_second]; linear_combination -(g (y+c)*K x y)*inv
  unfold transform; simp_rw [row]; rw [←Finset.mul_sum,show (∑ y,J (y+c))=∑ y,J y from Equiv.sum_comp (Equiv.addRight c) J]

theorem shifted_correlation (hk:rank C=8) (hr:Module.finrank F (radical C)=0)
    (f g:C→ℤ) (c:C) :
    256*(∑ x,f x*g (x+c))=∑ u,transform f u*transform g u*K u c := by
  have h:=transform_pair f (transform (fun x=>g (x+c)))
  simp_rw [transform_twice hk hr] at h
  simp_rw [transform_shift] at h
  rw [Finset.mul_sum]
  calc
    _=∑ x:C,f x*(256*g (x+c)):=Finset.sum_congr rfl (fun _ _=>by ring)
    _=_:=h.symm
    _=_:=Finset.sum_congr rfl (fun _ _=>by ring)

theorem cubic_positive (hk:rank C=8) (hr:Module.finrank F (radical C)=0)
    (f:C→ℤ) (pos:∀ x,0≤f x) : 0≤∑ u:C,(transform f u)^3 := by
  have p:=Finset.sum_nonneg (s:=Finset.univ) (fun c (_:c∈(Finset.univ:Finset C))=>mul_nonneg (pos c)
    (mul_nonneg (show (0:ℤ)≤256 by decide) (Finset.sum_nonneg (s:=(Finset.univ:Finset C)) (fun x _=>mul_nonneg (pos x) (pos (x+c))))))
  simp_rw [shifted_correlation hk hr f f,Finset.mul_sum] at p
  rw [Finset.sum_comm] at p
  have row (u:C):(∑ c:C,f c*(transform f u*transform f u*K u c))=(transform f u)^3:=by
    calc
      _=∑ c:C,(transform f u)^2*(f c*K u c):=Finset.sum_congr rfl (fun _ _=>by ring)
      _=_:=by rw [←Finset.mul_sum]; change (transform f u)^2*transform f u=_; ring
  simp_rw [row] at p; exact p
end Binary57.Marks
