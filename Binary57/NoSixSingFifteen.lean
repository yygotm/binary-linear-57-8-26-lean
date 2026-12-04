import Binary57.SixSingOrbit
import Binary57.FamilyFifteen11Close
import Binary57.FamilyFifteen12Close
import Binary57.FamilyFifteen13Close
import Binary57.FamilyFifteen14Close
import Binary57.FamilyFifteen15Close
import Binary57.FamilyFifteen16Close

namespace Binary57.Chart.SixSingRankFive
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2650000

theorem fixed_FamilyFifteen11 :
    (∀ x:Word 6,FamilyFifteen11.data.form x=canonicalForm true x) ∧
    (∀ x≠0,FamilyFifteen11.data.mass x=FamilyFifteen11.data.geometricHeight (canonicalZ 2 (rootRep 2 0)) x):=by decide +kernel

theorem fixed_FamilyFifteen12 :
    (∀ x:Word 6,FamilyFifteen12.data.form x=canonicalForm true x) ∧
    (∀ x≠0,FamilyFifteen12.data.mass x=FamilyFifteen12.data.geometricHeight (canonicalZ 2 (rootRep 2 1)) x):=by decide +kernel

theorem fixed_FamilyFifteen13 :
    (∀ x:Word 6,FamilyFifteen13.data.form x=canonicalForm true x) ∧
    (∀ x≠0,FamilyFifteen13.data.mass x=FamilyFifteen13.data.geometricHeight (canonicalZ 2 (rootRep 2 2)) x):=by decide +kernel

theorem fixed_FamilyFifteen14 :
    (∀ x:Word 6,FamilyFifteen14.data.form x=canonicalForm true x) ∧
    (∀ x≠0,FamilyFifteen14.data.mass x=FamilyFifteen14.data.geometricHeight (canonicalZ 2 (rootRep 2 3)) x):=by decide +kernel

theorem fixed_FamilyFifteen15 :
    (∀ x:Word 6,FamilyFifteen15.data.form x=canonicalForm true x) ∧
    (∀ x≠0,FamilyFifteen15.data.mass x=FamilyFifteen15.data.geometricHeight (canonicalZ 2 (rootRep 2 4)) x):=by decide +kernel

theorem fixed_FamilyFifteen16 :
    (∀ x:Word 6,FamilyFifteen16.data.form x=canonicalForm true x) ∧
    (∀ x≠0,FamilyFifteen16.data.mass x=FamilyFifteen16.data.geometricHeight (canonicalZ 2 (rootRep 2 5)) x):=by decide +kernel

theorem no_singular_fifteen {C:BinaryCode 57} (D:Chart C 6 2) (T:ExcessEvaluation D 6)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤42) (b11:11≤Binary60.lines C Finset.univ)
    (m:D.nConst=15) (s:D.qBase D.markSum=0) (ns:D.markSum≠0) (Q:Word 6→F)
    (par:∀ x,2∣wt (T.eval x)) (dim:Module.finrank F T.eval.range=5)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 7 x):False :=by
  obtain ⟨H⟩:=D.six_aux_singular_kernel_rank_five hk hd ev hf hi br hr empty 7 (by decide) (by decide) m ns s T Q par dim law
  obtain ⟨E,p,n,pq,hp,q,z⟩:=H.normalized_singular hk hd ev hf hi br hr empty 2 m ns s Q par law
  obtain ⟨i,b,A,f,z'⟩:=root_models D 2 E p n pq hp q z
  fin_cases i
  · have form (x:Word 6):D.qBase (A x)=FamilyFifteen11.data.form x:=(f x).trans (fixed_FamilyFifteen11.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyFifteen11.data A (canonicalZ 2 (rootRep 2 0))
      form z' fixed_FamilyFifteen11.2 hk ev br hr m
    exact FamilyFifteen11.no_model M hk hd ev hf hi br hr empty m top b11 (a ▸ form)
  · have form (x:Word 6):D.qBase (A x)=FamilyFifteen12.data.form x:=(f x).trans (fixed_FamilyFifteen12.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyFifteen12.data A (canonicalZ 2 (rootRep 2 1))
      form z' fixed_FamilyFifteen12.2 hk ev br hr m
    exact FamilyFifteen12.no_model M hk hd ev hf hi br hr empty m top b11 (a ▸ form)
  · have form (x:Word 6):D.qBase (A x)=FamilyFifteen13.data.form x:=(f x).trans (fixed_FamilyFifteen13.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyFifteen13.data A (canonicalZ 2 (rootRep 2 2))
      form z' fixed_FamilyFifteen13.2 hk ev br hr m
    exact FamilyFifteen13.no_model M hk hd ev hf hi br hr empty m top b11 (a ▸ form)
  · have form (x:Word 6):D.qBase (A x)=FamilyFifteen14.data.form x:=(f x).trans (fixed_FamilyFifteen14.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyFifteen14.data A (canonicalZ 2 (rootRep 2 3))
      form z' fixed_FamilyFifteen14.2 hk ev br hr m
    exact FamilyFifteen14.no_model M hk hd ev hf hi br hr empty m top b11 (a ▸ form)
  · have form (x:Word 6):D.qBase (A x)=FamilyFifteen15.data.form x:=(f x).trans (fixed_FamilyFifteen15.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyFifteen15.data A (canonicalZ 2 (rootRep 2 4))
      form z' fixed_FamilyFifteen15.2 hk ev br hr m
    exact FamilyFifteen15.no_model M hk hd ev hf hi br hr empty m top b11 (a ▸ form)
  · have form (x:Word 6):D.qBase (A x)=FamilyFifteen16.data.form x:=(f x).trans (fixed_FamilyFifteen16.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyFifteen16.data A (canonicalZ 2 (rootRep 2 5))
      form z' fixed_FamilyFifteen16.2 hk ev br hr m
    exact FamilyFifteen16.no_model M hk hd ev hf hi br hr empty m top b11 (a ▸ form)

end Binary57.Chart.SixSingRankFive
