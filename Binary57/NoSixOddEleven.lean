import Binary57.SixOddModelData
import Binary57.FamilyEleven03Close
import Binary57.FamilyEleven04Close
namespace Binary57.Chart.OddSixCoordinates
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic ExcessEvaluation NineQuotient28 LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2550000

theorem fixed_FamilyEleven03 :
    (∀ x:Word 6,FamilyEleven03.data.form x=modelQ 0 false x) ∧
    (∀ x≠0,FamilyEleven03.data.mass x=FamilyEleven03.data.geometricHeight (modelMarks 0 false) x):=by decide +kernel

theorem fixed_FamilyEleven04 :
    (∀ x:Word 6,FamilyEleven04.data.form x=modelQ 0 true x) ∧
    (∀ x≠0,FamilyEleven04.data.mass x=FamilyEleven04.data.geometricHeight (modelMarks 0 true) x):=by decide +kernel

theorem no_odd_eleven {C:BinaryCode 57} (D:Chart C 6 2) (T:ExcessEvaluation D 6)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤42) 
    (m:D.nConst=11) (s:D.qBase D.markSum=1) (ns:D.markSum≠0) (Q:Word 6→F)
    (par:∀ x,2∣wt (T.eval x)) (dim:Module.finrank F T.eval.range=5)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 5 x):False :=by
  obtain ⟨a,E,q,z⟩:=normal_model (T:=T) hk ev hf hi br hr empty 0 m s ns Q par dim law
  cases a
  · have f (x:Word 6):D.qBase (E x)=FamilyEleven03.data.form x:=(q x).trans (fixed_FamilyEleven03.1 x).symm
    obtain ⟨M,e⟩:=family_mass FamilyEleven03.data E (modelMarks 0 false)
      f z fixed_FamilyEleven03.2 hk ev br hr m
    exact FamilyEleven03.no_model M hk hd ev hf hi br hr empty m top (e ▸ f)
  · have f (x:Word 6):D.qBase (E x)=FamilyEleven04.data.form x:=(q x).trans (fixed_FamilyEleven04.1 x).symm
    obtain ⟨M,e⟩:=family_mass FamilyEleven04.data E (modelMarks 0 true)
      f z fixed_FamilyEleven04.2 hk ev br hr m
    exact FamilyEleven04.no_model M hk hd ev hf hi br hr empty m top (e ▸ f)
end Binary57.Chart.OddSixCoordinates
