import Binary57.Delta144
import Binary57.EightMarkOnly
import Binary57.FivePositiveClosed
import Binary57.AuxiliaryThirtySix
import Binary57.ZeroMarkImpossible
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192

 
def PlaneRestrictions {E:BinaryCode 57} (D:Chart E 6 2):Prop:=
  D.nConst∈[5,7,9,11,13,15] ∧ ((nonsing E).Nonempty → D.nConst=9) ∧
  (D.nConst=11 ∨ D.nConst=15 → D.markSum≠0) ∧
  (∀ h:ℕ,4≤h → h≤7 → D.nConst=2*h+1 → nonsing E=∅ → D.markSum≠0 →
    (mass (D.auxG h)=24 ∨ mass (D.auxG h)=28 ∨ (5≤h ∧ mass (D.auxG h)=36)))

theorem plane_restrictions {E:BinaryCode 57} (D:Chart E 6 2) (hk:rank E=8) (hd:HasMinDistanceAtLeast E 26)
    (ev:∀ x:E,2∣wt x.val) (hf:full E) (hi:Function.Injective (column E)) (br:delta E=112)
    (hr:Module.finrank F (radical E)=2) (top:∀ x:E,wt x.val≤44):PlaneRestrictions D:=by
  have only (p:(nonsing E).Nonempty):D.nConst=9:=by
    rcases D.marks_large hk hd ev hf hi (Or.inl br) hr top p with m|m
    · rw [D.five_positive_closed hk hd ev hf hi br hr m top] at p; exact (Finset.not_nonempty_empty p).elim
    · exact m
  refine ⟨D.small_eliminated hk hd ev hf hi (Or.inl br) hr top,only,?_,?_⟩
  · intro m
    have empty:nonsing E=∅:=by by_contra ne; have eq:=only (Finset.nonempty_iff_ne_empty.mpr ne); omega
    exact D.no_zero_eleven_fifteen hk hd ev br hr hf hi empty m
  · intro h low high m empty s
    rcases D.nonzero_weights hk hd ev br hr hf hi empty h low high m s with w|w|w|w
    · exact Or.inl w
    · exact Or.inr (Or.inl w)
    · exact (D.nonzero_unbalanced hk hd ev br hr hf h low high m s w).elim
    · have ne:=(D.thirtysix_excess hk hd ev br hr hf h low high m s w).1
      exact Or.inr (Or.inr ⟨by omega,w⟩)

 
theorem lateReduction (d26:Binary58.NoCode 55 7 26) :
    (∃ C:BinaryCode 57,rank C=8 ∧ HasMinDistanceAtLeast C 26) ↔
    ∃ E:BinaryCode 57,rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧ (∀ x:E,2∣wt x.val) ∧
      full E ∧ Function.Injective (column E) ∧
      ((delta E=112 ∧ Module.finrank F (radical E)=2 ∧ ∀ D:Chart E 6 2,PlaneRestrictions D) ∨
       (delta E=120 ∧ Module.finrank F (radical E)=0 ∧ (nonsing E).card=8)) ∧
      (∀ x:E,wt x.val≤44) ∧ 11≤Binary60.lines E Finset.univ := by
  constructor
  · intro ex; obtain ⟨E,k,d,ev,hf,hi,br,top,lines⟩:=(afterHyperbolic d26).mp ex
    refine ⟨E,k,d,ev,hf,hi,?_,top,lines⟩
    rcases br with ⟨b,r⟩|⟨b,r⟩
    · exact Or.inl ⟨b,r,fun D=>plane_restrictions D k d ev hf hi b r top⟩
    · exact Or.inr ⟨b,r,elliptic_eight_marks k d ev hf hi b r top⟩
  · rintro ⟨E,k,d,_⟩; exact ⟨E,k,d⟩
end Binary57
