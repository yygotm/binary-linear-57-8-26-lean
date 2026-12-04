import Binary57.Aux24EvenModel
import Binary57.FamilyEleven01Close
namespace Binary57.EightEven
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2650000

theorem fixed_FamilyEleven01 :
    (∀ x:Word 6,FamilyEleven01.data.form x=evenQ x) ∧
    (∀ x≠0,FamilyEleven01.data.mass x=FamilyEleven01.data.geometricHeight (evenMarks 3) x):=by decide +kernel

theorem no_even_eleven {C:BinaryCode 57} {D:Chart C 6 2}
    {T:ExcessEvaluation D 8} {L:Submodule F (Word 6)} (H:EvenChart24 D T L)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤42) 
    (m:D.nConst=11) (Q:L→F) (q0:Q 0=0) (degree:degreeLE 2 Q)
    (gauss:(∑ x:L,sign (Q x))=-4)
    (lawL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks 5 p.val)
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks 5 p):False :=by
  obtain ⟨k,hk',E,q,z⟩:=model_even H hk ev hf hi br hr empty 5 (by decide) Q q0 degree
    (by simpa only [show (5:ℕ)=5 by decide,ite_true] using gauss) lawL lawO
  have k3:k=3:=hk'.mpr rfl
  subst k
  have f (x:Word 6):D.qBase (E x)=FamilyEleven01.data.form x:=(q x).trans (fixed_FamilyEleven01.1 x).symm
  obtain ⟨M,e⟩:=family_mass FamilyEleven01.data E (evenMarks 3)
    f z fixed_FamilyEleven01.2 hk ev br hr m
  exact FamilyEleven01.no_model M hk hd ev hf hi br hr empty m top (e ▸ f)

end Binary57.EightEven
