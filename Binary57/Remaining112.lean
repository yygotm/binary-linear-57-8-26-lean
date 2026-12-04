import Binary57.Residual112
import Binary57.NoEllipticSeven
import Binary57.LargeCap42
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical
set_option maxRecDepth 8192

def Remaining112 {E:BinaryCode 57} (D:Chart E 6 2) : Prop :=
  PlaneRestrictions D ∧ Residual112 D ∧
  (D.nConst=9 ∨ D.nConst=11 ∨ D.nConst=13 ∨ D.nConst=15)

 

theorem remaining112_reduction (d26:D26) :
    (∃ C:BinaryCode 57,rank C=8 ∧ HasMinDistanceAtLeast C 26) ↔
    ∃ E:BinaryCode 57,rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧ (∀ x:E,2∣wt x.val) ∧
      full E ∧ Function.Injective (column E) ∧ delta E=112 ∧ Module.finrank F (radical E)=2 ∧
      (∃ D:Chart E 6 2,Remaining112 D) ∧
      (∀ D:Chart E 6 2,Remaining112 D) ∧
      (∀ x:E,wt x.val≤42) ∧ 11≤Binary60.lines E Finset.univ := by
  constructor
  · intro ex
    obtain ⟨E,k,d,ev,hf,hi,b,r,p,w,l⟩:=(residualReduction d26).mp ex
    have zeroAt (D:Chart E 6 2) (n:D.nConst≠9):nonsing E=∅:=by
      by_contra ne
      exact n ((p D).1.2.1 (Finset.nonempty_iff_ne_empty.mpr ne))
    have rest (D:Chart E 6 2):Remaining112 D:=by
      have x: D.nConst≠7:=fun j=>D.no_elliptic_seven k d ev hf hi b r j (zeroAt D (by omega))
      exact ⟨(p D).1,(p D).2,(p D).2.1.resolve_left x⟩
    obtain ⟨D⟩:=exists_chart k r (by decide : 6+2=8)
    have cap:∀ x:E,wt x.val≤42:=by
      by_cases m:D.nConst=9
      · exact D.nine_cap42 k d ev hf hi b r m w
      · exact D.large_cap42 k d ev hf hi b r (zeroAt D m) (rest D).2.2 w
    exact ⟨E,k,d,ev,hf,hi,b,r,⟨D,rest D⟩,rest,cap,l⟩
  · rintro ⟨E,k,d,_⟩
    exact ⟨E,k,d⟩
end Binary57
