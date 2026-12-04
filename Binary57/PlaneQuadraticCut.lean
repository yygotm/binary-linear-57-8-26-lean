import Binary57.PlaneSpectrum19
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem cut16 (g:Word 6→F) (d:degreeLE 2 g) (m:mass g=16) (l:Word 6→ₗ[F] F):
    8∣∑ x:Word 6,((g x).val:ℤ)*(l x).val := by
  classical
  have sg:(∑ x,sign (g x))=32:=by
    have h:=signed_weight g
    have v: (∑ x,((g x).val:ℤ))=(mass g:ℤ):=by simp only [mass,Nat.cast_sum]
    rw [v,m] at h; exact h
  let a:=CodeArithmetic.polarMap d
  have same:HasPolar (fun x=>g x+l x) a:=by
    intro x u; dsimp only; rw [map_add,map_zero,add_zero,hasPolar_of_degree d x u]; dsimp [a]; ring
  have base:=gauss_squared (hasPolar_of_degree d); rw [sg] at base
  have twist:=gauss_squared same
  change _=0 ∨ _=(2:ℤ)^(2*6-Module.finrank F (CodeArithmetic.polarMap d).range) at twist
  have key:(2:ℤ)^(2*6-Module.finrank F (CodeArithmetic.polarMap d).range)=1024:=(base.resolve_left (by decide)).symm
  rw [key] at twist
  let s:=∑ x:Word 6,sign (g x+l x)
  have opts:s=0 ∨ s=32 ∨ s= -32:=by
    change s^2=0 ∨ s^2=1024 at twist; rcases twist with a|a
    · left; nlinarith [sq_nonneg s]
    · right; exact sq_eq_sq_iff_eq_or_eq_neg.mp (show s^2=(32:ℤ)^2 by omega)
  have four (x:Word 6):4*(((g x).val:ℤ)*(l x).val)=1-sign (g x)-sign (l x)+sign (g x+l x):=
    (by decide : ∀ a b:F,4*((a.val:ℤ)*b.val)=1-sign a-sign b+sign (a+b)) _ _
  have tot:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>four x)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    show Fintype.card (Word 6)=64 by decide,nsmul_eq_mul,mul_one,sg] at tot
  have c:=char_sum l.toAddMonoidHom; change (∑ x,sign (l x))=_ at c; rw [c] at tot
  change 4*(∑ x:Word 6,((g x).val:ℤ)*(l x).val)=64-32-(if l.toAddMonoidHom=0 then ((Fintype.card (Word 6)):ℤ) else 0)+s at tot
  rw [show Fintype.card (Word 6)=64 by decide] at tot
  split_ifs at tot <;> rcases opts with h|h|h <;> omega

theorem quadratic_small_mass (g:Word 6→F) (d:degreeLE 2 g) (lo:mass g≤24):
    mass g=0 ∨ mass g=16 ∨ mass g=24 := by
  let r:=Module.finrank F (CodeArithmetic.polarMap d).range
  have b: r≤6:=by have h:=Submodule.finrank_le (CodeArithmetic.polarMap d).range; rwa [Module.finrank_fin_fun] at h
  have q:=quadratic_weights d
  change 2*(mass g:ℤ)=2^6 ∨ 2*(mass g:ℤ)=2^6-2^(6-r/2) ∨ 2*(mass g:ℤ)=2^6+2^(6-r/2) at q
  exact (show ∀ r w:ℕ,r≤6 → w≤24 → (2*(w:ℤ)=2^6 ∨ 2*(w:ℤ)=2^6-2^(6-r/2) ∨ 2*(w:ℤ)=2^6+2^(6-r/2)) → w=0 ∨ w=16 ∨ w=24 from by
    intro r w hr hw q; interval_cases r <;> norm_num at q <;> omega) r _ b lo q
end Binary57.Chart
