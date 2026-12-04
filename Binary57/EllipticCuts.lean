import Binary57.EllipticMass
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C:BinaryCode 57}
noncomputable def perpMass (f:C→ℤ) (c:C) := ∑ x:C,if dot x.val c.val=0 then f x else 0
noncomputable def crossMass (f:C→ℤ) (c d:C) := ∑ x:C,if dot x.val c.val=0 ∧ dot x.val d.val=0 then f x else 0

theorem perp_transform (f:C→ℤ) (c:C) : 2*perpMass f c=(∑ x:C,f x)+transform f c := by
  unfold perpMass transform; rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _; rw [kernel_sym c x]
  by_cases z:dot x.val c.val=0 <;> simp [K,sign,z] <;> ring

theorem cross_transform (f:C→ℤ) (c d:C) : 4*crossMass f c d=(∑ x:C,f x)+transform f c+transform f d+transform f (c+d) := by
  unfold crossMass transform; simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _; rw [kernel_shift,kernel_sym c x,kernel_sym d x]
  by_cases a:dot x.val c.val=0 <;> by_cases b:dot x.val d.val=0 <;> simp [K,sign,a,b] <;> ring

theorem perp_formula (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (ell:delta C=120) (hr:Module.finrank F (radical C)=0) (c:C) (qc:halfBit c.val=1) :
    perpMass L c=14+2*(nonsing C).card-4*L c := by
  have p:=perp_transform L c; rw [L_total hk ev hf hi ell hr,L_eigen hk ev ell hr c qc] at p; omega

 
theorem cross_formula (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (ell:delta C=120) (hr:Module.finrank F (radical C)=0) (c d:C) (qc:halfBit c.val=1)
    (qd:halfBit d.val=1) (pair:dot c.val d.val=1) :
    crossMass L c d=7+(nonsing C).card-2*(L c+L d+L (c+d)) := by
  have z:=halfBit_add ev c d; rw [qc,qd,pair] at z
  have e:halfBit (c+d).val=1:=z.trans (by decide)
  have p:=cross_transform L c d
  rw [L_total hk ev hf hi ell hr,L_eigen hk ev ell hr c qc,L_eigen hk ev ell hr d qd,L_eigen hk ev ell hr (c+d) e] at p; omega
theorem cross_nonneg (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (c d:C) :
    0≤crossMass L c d := by
  apply Finset.sum_nonneg; intro x _; split <;> first | exact L_nonneg hd ev x | rfl
end Binary57.Marks
