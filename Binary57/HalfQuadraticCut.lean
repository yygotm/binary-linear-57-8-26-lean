import Binary57.RestrictedWalsh
import Binary60.W8Five
import Binary57.BinaryScalarIndex
import Binary57.CutGeometry
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem cut8 (g:Word 5→F) (d:degreeLE 2 g) (m:mass g=8) (l:Word 5→ₗ[F] F):
    4∣∑ x:Word 5,((g x).val:ℤ)*(l x).val := by
  classical
  have sg:(∑ x,sign (g x))=16:=by
    have h:=signed_weight g
    have v: (∑ x,((g x).val:ℤ))=(mass g:ℤ):=by simp only [mass,Nat.cast_sum]
    rw [v,m] at h; exact h
  let a:=CodeArithmetic.polarMap d
  have same:HasPolar (fun x=>g x+l x) a:=by
    intro x u; dsimp only; rw [map_add,map_zero,add_zero,hasPolar_of_degree d x u]; dsimp [a]; ring
  have base:=gauss_squared (hasPolar_of_degree d); rw [sg] at base
  have twist:=gauss_squared same
  change _=0 ∨ _=(2:ℤ)^(2*5-Module.finrank F (CodeArithmetic.polarMap d).range) at twist
  have key:(2:ℤ)^(2*5-Module.finrank F (CodeArithmetic.polarMap d).range)=256:=(base.resolve_left (by decide)).symm
  rw [key] at twist
  let s:=∑ x:Word 5,sign (g x+l x)
  have opts:s=0 ∨ s=16 ∨ s= -16:=by
    change s^2=0 ∨ s^2=256 at twist; rcases twist with a|a
    · left; nlinarith [sq_nonneg s]
    · right; exact sq_eq_sq_iff_eq_or_eq_neg.mp (show s^2=(16:ℤ)^2 by omega)
  have four (x:Word 5):4*(((g x).val:ℤ)*(l x).val)=1-sign (g x)-sign (l x)+sign (g x+l x):=
    (by decide : ∀ a b:F,4*((a.val:ℤ)*b.val)=1-sign a-sign b+sign (a+b)) _ _
  have tot:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>four x)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    show Fintype.card (Word 5)=32 by decide,nsmul_eq_mul,mul_one,sg] at tot
  have c:=char_sum l.toAddMonoidHom; change (∑ x,sign (l x))=_ at c; rw [c] at tot
  change 4*(∑ x:Word 5,((g x).val:ℤ)*(l x).val)=32-16-(if l.toAddMonoidHom=0 then ((Fintype.card (Word 5)):ℤ) else 0)+s at tot
  rw [show Fintype.card (Word 5)=32 by decide] at tot
  split_ifs at tot <;> rcases opts with h|h|h <;> omega

end Binary57.Chart
