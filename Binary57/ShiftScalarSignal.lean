import Binary57.FullScalarWalsh
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem restricted_shifted_signal (hi:Function.Injective (column C)) (E:Word 5→ₗ[F] Word 6)
    (inj:Function.Injective E) (l:Word 2→+F) (p z:Word 5→+F) :
    let X:=∑ x:Word 5,(sign (p x)*D.signedGroup l (E x))*sign (z x)
    0≤X ∧ X≤64 := by
  have h:=D.restricted_signal hi E inj l (p+z)
  have eq (x:Word 5) : sign (p x)*D.signedGroup l (E x)*sign (z x)=
      D.signedGroup l (E x)*sign ((p+z) x) := by rw [AddMonoidHom.add_apply,sign_add]; ring
  simpa only [eq] using h

theorem signal_swaps (u v:ℤ) (b:F) :
    4*(if b=1 then v-u else u)-2*v=sign b*(4*u-2*v) ∧
    (if b=1 then v-u else u)*(v-(if b=1 then v-u else u))=u*(v-u) := by
  rcases Binary60.Low.bitCases b with h|h <;> simp [h,sign] <;> constructor <;> ring

theorem swap_linear_full (hi:Function.Injective (column C)) (l:Word 2→+F) (p z:Word 6→+F) :
    let X:=∑ x:Word 6,(sign (p x)*D.signedGroup l x)*sign (z x)
    0≤X ∧ X≤64 := by
  have h:=D.full_signal hi l (p+z)
  have eq (x:Word 6) : sign (p x)*D.signedGroup l x*sign (z x)=
      D.signedGroup l x*sign ((p+z) x) := by rw [AddMonoidHom.add_apply,sign_add]; ring
  simpa only [eq] using h
end Binary57.Chart
