import Binary57.Aux24EvenModel
import Binary57.FamilyFifteen04Close
import Binary57.FamilyFifteen05Close
import Binary57.FamilyFifteen06Close
namespace Binary57.EightEven
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2650000

theorem fixed_FamilyFifteen04 :
    (∀ x:Word 6,FamilyFifteen04.data.form x=evenQ x) ∧
    (∀ x≠0,FamilyFifteen04.data.mass x=FamilyFifteen04.data.geometricHeight (evenMarks 0) x):=by decide +kernel

theorem fixed_FamilyFifteen05 :
    (∀ x:Word 6,FamilyFifteen05.data.form x=evenQ x) ∧
    (∀ x≠0,FamilyFifteen05.data.mass x=FamilyFifteen05.data.geometricHeight (evenMarks 1) x):=by decide +kernel

theorem fixed_FamilyFifteen06 :
    (∀ x:Word 6,FamilyFifteen06.data.form x=evenQ x) ∧
    (∀ x≠0,FamilyFifteen06.data.mass x=FamilyFifteen06.data.geometricHeight (evenMarks 2) x):=by decide +kernel

theorem no_even_fifteen {C:BinaryCode 57} {D:Chart C 6 2}
    {T:ExcessEvaluation D 8} {L:Submodule F (Word 6)} (H:EvenChart24 D T L)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤42) (b11:11≤Binary60.lines C Finset.univ) 
    (m:D.nConst=15) (Q:L→F) (q0:Q 0=0) (degree:degreeLE 2 Q)
    (gauss:(∑ x:L,sign (Q x))=4)
    (lawL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks 7 p.val)
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks 7 p):False :=by
  obtain ⟨k,hk',E,q,z⟩:=model_even H hk ev hf hi br hr empty 7 (by decide) Q q0 degree
    (by simpa only [show (7:ℕ)≠5 by decide,ite_false] using gauss) lawL lawO
  have no:k≠3:=fun t=>(by decide : (7:ℕ)≠5) (hk'.mp t)
  fin_cases k

  · have f (x:Word 6):D.qBase (E x)=FamilyFifteen04.data.form x:=(q x).trans (fixed_FamilyFifteen04.1 x).symm
    obtain ⟨M,e⟩:=family_mass FamilyFifteen04.data E (evenMarks 0)
      f z fixed_FamilyFifteen04.2 hk ev br hr m
    exact FamilyFifteen04.no_model M hk hd ev hf hi br hr empty m top b11 (e ▸ f)
  · have f (x:Word 6):D.qBase (E x)=FamilyFifteen05.data.form x:=(q x).trans (fixed_FamilyFifteen05.1 x).symm
    obtain ⟨M,e⟩:=family_mass FamilyFifteen05.data E (evenMarks 1)
      f z fixed_FamilyFifteen05.2 hk ev br hr m
    exact FamilyFifteen05.no_model M hk hd ev hf hi br hr empty m top b11 (e ▸ f)
  · have f (x:Word 6):D.qBase (E x)=FamilyFifteen06.data.form x:=(q x).trans (fixed_FamilyFifteen06.1 x).symm
    obtain ⟨M,e⟩:=family_mass FamilyFifteen06.data E (evenMarks 2)
      f z fixed_FamilyFifteen06.2 hk ev br hr m
    exact FamilyFifteen06.no_model M hk hd ev hf hi br hr empty m top b11 (e ▸ f)
  · exact (no rfl).elim
end Binary57.EightEven
