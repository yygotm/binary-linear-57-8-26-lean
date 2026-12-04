import Binary57.SixOddModelData
import Binary57.FamilyThirteen07Close
import Binary57.FamilyThirteen08Close
namespace Binary57.Chart.OddSixCoordinates
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic ExcessEvaluation NineQuotient28 LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2550000

theorem fixed_FamilyThirteen07 :
    (∀ x:Word 6,FamilyThirteen07.data.form x=modelQ 1 false x) ∧
    (∀ x≠0,FamilyThirteen07.data.mass x=FamilyThirteen07.data.geometricHeight (modelMarks 1 false) x):=by decide +kernel

theorem fixed_FamilyThirteen08 :
    (∀ x:Word 6,FamilyThirteen08.data.form x=modelQ 1 true x) ∧
    (∀ x≠0,FamilyThirteen08.data.mass x=FamilyThirteen08.data.geometricHeight (modelMarks 1 true) x):=by decide +kernel

theorem no_odd_thirteen {C:BinaryCode 57} (D:Chart C 6 2) (T:ExcessEvaluation D 6)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤42) (b11:11≤Binary60.lines C Finset.univ) 
    (m:D.nConst=13) (s:D.qBase D.markSum=1) (ns:D.markSum≠0) (Q:Word 6→F)
    (par:∀ x,2∣wt (T.eval x)) (dim:Module.finrank F T.eval.range=5)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 6 x):False :=by
  obtain ⟨a,E,q,z⟩:=normal_model (T:=T) hk ev hf hi br hr empty 1 m s ns Q par dim law
  cases a
  · have f (x:Word 6):D.qBase (E x)=FamilyThirteen07.data.form x:=(q x).trans (fixed_FamilyThirteen07.1 x).symm
    obtain ⟨M,e⟩:=family_mass FamilyThirteen07.data E (modelMarks 1 false)
      f z fixed_FamilyThirteen07.2 hk ev br hr m
    exact FamilyThirteen07.no_model M hk hd ev hf hi br hr empty m top b11 (e ▸ f)
  · have f (x:Word 6):D.qBase (E x)=FamilyThirteen08.data.form x:=(q x).trans (fixed_FamilyThirteen08.1 x).symm
    obtain ⟨M,e⟩:=family_mass FamilyThirteen08.data E (modelMarks 1 true)
      f z fixed_FamilyThirteen08.2 hk ev br hr m
    exact FamilyThirteen08.no_model M hk hd ev hf hi br hr empty m top b11 (e ▸ f)
end Binary57.Chart.OddSixCoordinates
