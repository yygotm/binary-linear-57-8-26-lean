import Binary57.EllipticPlaneReduction
import Binary57.NoEllipticFive
import Binary57.NineScoreTotals
import Binary57.SevenThree
import Binary57.Seven5Close
import Binary57.NineTwoClosed
import Binary57.Fifteen36Peak
import Binary57.ThirteenZeroProfile
import Binary57.NoRank36Small
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical
set_option maxRecDepth 8192

 
def Residual112 {E:BinaryCode 57} (D:Chart E 6 2) : Prop :=
  (D.nConst=7 ∨ D.nConst=9 ∨ D.nConst=11 ∨ D.nConst=13 ∨ D.nConst=15) ∧
  (nonsing E).card≤1 ∧
  (∀ m:D.nConst=7, ∃ w:Word 7,
    wt w=4 ∧ (D.siteEval m).range=(Binary60.dotLin w).ker) ∧
  (∀ h:ℕ,4≤h → h≤7 → D.nConst=2*h+1 → nonsing E=∅ → D.markSum≠0 →
    mass (D.auxG h)=24 ∨ mass (D.auxG h)=28) ∧
  (D.nConst=13 → D.markSum=0 → (mass (D.auxG 6)=36 ∨ mass (D.auxG 6)=40))

theorem residual112 {E:BinaryCode 57} (D:Chart E 6 2) (hk:rank E=8)
    (hd:HasMinDistanceAtLeast E 26) (ev:∀ x:E,2∣wt x.val) (hf:full E)
    (hi:Function.Injective (column E)) (br:delta E=112) (hr:Module.finrank F (radical E)=2)
    (top:∀ x:E,wt x.val≤44) : Residual112 D := by
  have p:=plane_restrictions D hk hd ev hf hi br hr top
  have m:=p.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  have nf:D.nConst≠5 := fun f=>D.no_elliptic_five hk hd ev hf hi br hr f top
  refine ⟨m.resolve_left nf,?_,?_,?_,?_⟩
  · by_contra! many
    have n:=p.2.1 (Finset.card_pos.mp (by omega))
    by_cases t:(nonsing E).card=2
    · exact D.no_nine_two hk hd ev hf hi br hr n top t
    · exact D.no_nine_many hk hd ev hf hi br hr n top (by omega)
  · intro eq
    have empty:nonsing E=∅:=by
      by_contra ne
      have n:=p.2.1 (Finset.nonempty_iff_ne_empty.mpr ne)
      omega
    obtain ⟨w,t,ran⟩:=D.seven_check_shortlist hk hd ev hf hi br hr eq empty
    exact ⟨w,t.resolve_right (fun e=>LocalPrices.Seven5.no_seven_check5 D hk hd ev hf hi br hr eq empty w e ran),ran⟩
  · intro h lo high eq empty s
    rcases p.2.2.2 h lo (by omega) eq empty s with a|a|a
    · exact Or.inl a
    · exact Or.inr a
    · by_cases t:h=7
      · subst h
        exact (LocalPrices.Fifteen36.no_fifteen36 D hk hd ev hf hi br hr empty (by omega) top s a.2).elim
      · exact (LocalPrices.no_rank36_small D hk hd ev hf hi br hr empty top h lo (by omega) eq s a.2).elim
  · intro m s
    have empty:nonsing E=∅:=by
      by_contra ne
      have r:=p.2.1 (Finset.nonempty_iff_ne_empty.mpr ne)
      omega
    exact (D.thirteen_zero_aux hk hd ev hf hi br hr empty m s).1

 

theorem residualReduction (d26:D26) :
    (∃ C:BinaryCode 57,rank C=8 ∧ HasMinDistanceAtLeast C 26) ↔
    ∃ E:BinaryCode 57,rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧ (∀ x:E,2∣wt x.val) ∧
      full E ∧ Function.Injective (column E) ∧ delta E=112 ∧ Module.finrank F (radical E)=2 ∧
      (∀ D:Chart E 6 2,PlaneRestrictions D ∧ Residual112 D) ∧
      (∀ x:E,wt x.val≤44) ∧ 11≤Binary60.lines E Finset.univ := by
  constructor
  · intro ex
    obtain ⟨E,k,d,ev,hf,hi,b,r,p,w,l⟩:=(ellipticPlaneReduction d26).mp ex
    exact ⟨E,k,d,ev,hf,hi,b,r,fun D=>⟨p D,residual112 D k d ev hf hi b r w⟩,w,l⟩
  · rintro ⟨E,k,d,_⟩
    exact ⟨E,k,d⟩
end Binary57
