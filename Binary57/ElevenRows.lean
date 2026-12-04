import Binary57.ElevenShape
namespace Binary57.BalancedChart
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
variable {C : BinaryCode 57} (D : BalancedChart C)

def rowScore (b : F) (f : Word 2 → ℤ) : ℤ :=
  8*(∑ u,(2*f u+1-((b+u 0).val:ℤ))^3) -
  15*(-2*(f 0+f r01-f r10-f r11+sign b))^2

def floorScore (a : ℕ) : ℤ := if a=4 then -44 else if a=6 then 468 else 3572

theorem score_of_shape (b : F) {a : ℕ} {f : Word 2 → ℤ}
    (shape : (a=4 ∧ f=fun _ => 0) ∨ (a=6 ∧ ∃ v,f=spike 2 v) ∨
      (a=8 ∧ f=fun _ => 1) ∨ (a=8 ∧ ∃ v,f=spike 4 v)) :
    floorScore a-3072*(f 0%2) ≤ rowScore b f := by
  rcases shape with ⟨rfl,rfl⟩|⟨rfl,v,rfl⟩|⟨rfl,rfl⟩|⟨rfl,v,rfl⟩
  · revert b; decide +kernel
  · revert b v; decide +kernel
  · revert b; decide +kernel
  · revert b v; decide +kernel

def cube (z : Word 6) : ℤ := ∑ u,(tval (D.word z u).val)^3

theorem score_eq (ev : ∀ x : C,2 ∣ wt x.val) (z : Word 6) :
    rowScore (D.Q z 0) (D.T z)=8*D.cube z-15*(D.signedGroup etaChar z)^2 := by
  have eq (u : Word 2) : tval (D.word z u).val=2*D.T z u+1-((D.Q z 0+u 0).val:ℤ) := by
    have h := four_height (ev (D.word z u))
    have w := weight_t (ev (D.word z u))
    change 4*D.T z u=(wt (D.word z u).val:ℤ)-28+2*(D.Q z u).val at h
    rw [D.q_slice ev] at h
    change (wt (D.word z u).val:ℤ)=_ at w
    omega
  simp only [rowScore,cube,eq,(D.three_signs ev z).2.2]

theorem sum_cubes (hk : rank C=8) (hf : full C) (hi : Function.Injective (column C))
    (ev : ∀ x : C,2 ∣ wt x.val) (h1 : D.W 0 r01=32) (h2 : D.W 0 r10=30)
    (h3 : D.W 0 r11=30) :
    ∑ z ∈ Nz,D.cube z=6074-24*Binary60.lines C Finset.univ := by
  have all := (shifted_all hk hf hi ev).2.2
  have eq := D.coords.toEquiv.sum_comp (fun x : C => (tval x.val)^3)
  rw [Fintype.sum_prod_type] at eq
  change (∑ z,D.cube z)=_ at eq
  have root : D.cube 0= -2154 := by
    unfold cube
    rw [sum_four]
    simp only [tval]; change (((D.W 0 0:ℤ)-26)/2)^3+(((D.W 0 r01:ℤ)-26)/2)^3+
      (((D.W 0 r10:ℤ)-26)/2)^3+(((D.W 0 r11:ℤ)-26)/2)^3=_
    rw [D.W00,h1,h2,h3]; decide
  have cut := nonzero_sum D.cube
  rw [root,eq,all] at cut
  omega

end Binary57.BalancedChart
