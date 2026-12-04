import Binary57.WalshFlat
import Binary57.FrameFull
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
namespace Chart
variable {C : BinaryCode 57} (D : Chart C 4 4)

theorem sign_parity (l : Word 4 →+ F) (z : Word 4) :
    2∣(D.signedGroup l z-(D.group l).card) := by
  have row (p : Fin 57) : (2:ℤ)∣sign (D.phase p z)-1 :=
    (by decide : ∀ a : F,(2:ℤ)∣sign a-1) _
  have s := Finset.dvd_sum (s:=D.group l) (fun p _ => row p)
  simpa [signedGroup,Finset.sum_sub_distrib] using s

theorem three_balanced (l : Word 4 →+ F) {x y z : Word 4}
    (a : D.signedGroup l x=0) (b : D.signedGroup l y=0) (c : D.signedGroup l z=0) :
    4∣D.signedGroup l (x+y+z) := by
  have point (p : Fin 57) : (4:ℤ)∣sign (D.phase p (x+y+z))-sign (D.phase p x)-
      sign (D.phase p y)-sign (D.phase p z)+2 := by
    simp only [map_add]; exact (by decide : ∀ a b c : F,(4:ℤ)∣sign (a+b+c)-sign a-sign b-sign c+2) _ _ _
  have h := Finset.dvd_sum (s:=D.group l) (fun p _ => point p)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h
  change 4∣D.signedGroup l (x+y+z)-D.signedGroup l x-D.signedGroup l y-D.signedGroup l z+
    (D.group l).card*2 at h
  have s := D.sign_parity l x; rw [a] at s; rw [a,b,c] at h; omega

theorem zero_sign_of_constant (l : Word 4 →+ F) (ne : l≠0) {z : Word 4}
    (const : ∀ u,wt (D.word z u).val=28) : D.signedGroup l z=0 := by
  have wh := D.weight_char l z
  rw [if_neg ne] at wh; simp_rw [const] at wh
  have ch := char_sum l; rw [if_neg ne] at ch
  rw [← Finset.mul_sum,ch,mul_zero] at wh; norm_num1 at wh; omega

theorem eight_level (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96)
    {a b c : Word 4} (const : ∀ z ∈ [a,b,c],∀ u,wt (D.word z u).val=28)
    (sum : ∑ u,D.fibreH (a+b+c) u=8) (nn : ∀ u,0≤D.fibreH (a+b+c) u)
    (exclude : ∀ u,D.fibreH (a+b+c) u≠2 ∧ D.fibreH (a+b+c) u≠4 ∧ D.fibreH (a+b+c) u≠8) :
    (∀ u,D.fibreH (a+b+c) u=0 ∨ D.fibreH (a+b+c) u=1) ∧
    (Finset.univ.filter (fun u => D.fibreH (a+b+c) u=1)).card=8 := by
  let h := D.fibreH (a+b+c)
  have div (ξ : Word 4) : (∑ u,h u) ∣ walsh h ξ := by
    by_cases e : ξ=0
    · simp [e,walsh,dot,sign]
    change _ ∣ walsh (D.fibreH _) ξ; rw [D.walsh_height hk ev ell _ _ e]
    have non : dotHom ξ≠0 := fun eq => e ((dotHom_eq_zero _).mp eq)
    have one (z) (hz : z∈[a,b,c]) := D.zero_sign_of_constant (dotHom ξ) non (const z hz)
    have z := D.three_balanced (dotHom ξ) (one a (by simp)) (one b (by simp)) (one c (by simp))
    change ∑ u,h u=8 at sum
    rw [sum]; omega
  have values (u : Word 4) : h u=0 ∨ h u=1 := by
    by_cases z : h u=0
    · exact Or.inl z
    have p : 0<h u := lt_of_le_of_ne (nn u) (Ne.symm z)
    have k := flat_level_divides h nn div p
    change ∑ u,h u=8 at sum; rw [sum] at k
    have d : h u∣8 := ⟨_,k.symm⟩
    have cap := Int.le_of_dvd (by decide : (0:ℤ)<8) d
    have no := exclude u; change h u≠2 ∧ h u≠4 ∧ h u≠8 at no
    interval_cases e : h u <;> simp_all
  refine ⟨values,?_⟩
  have row (u : Word 4) : h u=if h u=1 then 1 else 0 := by rcases values u with e|e <;> simp [e]
  change ∑ u,h u=8 at sum
  have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _ => row u)
  rw [← Finset.sum_filter] at eq; simp only [Finset.sum_const,nsmul_eq_mul,mul_one,sum] at eq
  exact_mod_cast eq.symm
end Chart
end Binary57
