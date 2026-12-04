import Binary57.NoNine28NonsingularSum
import Binary57.NineAux28SingularModels
import Binary57.FamilyNine05Close
import Binary57.FamilyNine06Close
import Binary57.FamilyNine07Close
import Binary57.FamilyNine08Close
import Binary57.Remaining112Singular
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic Marks Chart LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem Chart.no_nine28 (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (m:D.nConst=9) (ns:D.markSum≠0)
    (w:mass (D.auxG 4)=28) (cap:∀ x:C,wt x.val≤42) : False := by
  rcases Binary60.Low.bitCases (D.qBase D.markSum) with s|s
  · rcases NineSing28.singular28_models hk hd ev hf hi br hr empty m ns s w with a|a|a|a
    · obtain ⟨M,q⟩:=a
      exact FamilyNine05.no_model M hk hd ev hf hi br hr empty m cap q
    · obtain ⟨M,q⟩:=a
      exact FamilyNine06.no_model M hk hd ev hf hi br hr empty m cap q
    · obtain ⟨M,q⟩:=a
      exact FamilyNine07.no_model M hk hd ev hf hi br hr empty m cap q
    · obtain ⟨M,q⟩:=a
      exact FamilyNine08.no_model M hk hd ev hf hi br hr empty m cap q
  · exact D.no_nine28_nonsingular_sum hk hd ev hf hi br hr empty m ns s w cap

 
theorem remaining112_after_nine28 (d26:D26) :
    (∃ C:BinaryCode 57,rank C=8 ∧ HasMinDistanceAtLeast C 26) ↔
    ∃ E:BinaryCode 57,rank E=8 ∧ HasMinDistanceAtLeast E 26 ∧ (∀ x:E,2∣wt x.val) ∧
      full E ∧ Function.Injective (column E) ∧ delta E=112 ∧ Module.finrank F (radical E)=2 ∧
      nonsing E=∅ ∧ (∃ D:Chart E 6 2,RemainingAfter36 D) ∧
      (∀ D:Chart E 6 2,RemainingAfter36 D ∧
        (D.nConst=9→D.markSum≠0→mass (D.auxG 4)=24)) ∧
      (∀ x:E,wt x.val≤42) ∧ 11≤Binary60.lines E Finset.univ :=by
  constructor
  · intro h
    obtain ⟨E,hk,hd,ev,hf,hi,br,hr,empty,ex,all,cap,b11⟩:=(remaining112_singular d26).mp h
    refine ⟨E,hk,hd,ev,hf,hi,br,hr,empty,ex,fun X=>⟨all X,fun m ns=>?_⟩,cap,b11⟩
    have opts:mass (X.auxG 4)=24 ∨ mass (X.auxG 4)=28:=
      (all X).1.2.1.2.2.2.1 4 (by decide) (by decide) m empty ns
    exact opts.resolve_right (fun w=>X.no_nine28 hk hd ev hf hi br hr empty m ns w cap)
  · rintro ⟨E,hk,hd,_⟩
    exact ⟨E,hk,hd⟩

end Binary57
