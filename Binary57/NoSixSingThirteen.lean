import Binary57.SixSingOrbit
import Binary57.FamilyThirteen09Close
import Binary57.FamilyThirteen10Close
import Binary57.FamilyThirteen11Close
import Binary57.FamilyThirteen12Close
import Binary57.FamilyThirteen13Close
import Binary57.FamilyThirteen14Close

namespace Binary57.Chart.SixSingRankFive
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2650000

theorem fixed_FamilyThirteen09 :
    (∀ x:Word 6,FamilyThirteen09.data.form x=canonicalForm false x) ∧
    (∀ x≠0,FamilyThirteen09.data.mass x=FamilyThirteen09.data.geometricHeight (canonicalZ 1 (rootRep 1 0)) x):=by decide +kernel

theorem fixed_FamilyThirteen10 :
    (∀ x:Word 6,FamilyThirteen10.data.form x=canonicalForm false x) ∧
    (∀ x≠0,FamilyThirteen10.data.mass x=FamilyThirteen10.data.geometricHeight (canonicalZ 1 (rootRep 1 1)) x):=by decide +kernel

theorem fixed_FamilyThirteen11 :
    (∀ x:Word 6,FamilyThirteen11.data.form x=canonicalForm false x) ∧
    (∀ x≠0,FamilyThirteen11.data.mass x=FamilyThirteen11.data.geometricHeight (canonicalZ 1 (rootRep 1 2)) x):=by decide +kernel

theorem fixed_FamilyThirteen12 :
    (∀ x:Word 6,FamilyThirteen12.data.form x=canonicalForm false x) ∧
    (∀ x≠0,FamilyThirteen12.data.mass x=FamilyThirteen12.data.geometricHeight (canonicalZ 1 (rootRep 1 3)) x):=by decide +kernel

theorem fixed_FamilyThirteen13 :
    (∀ x:Word 6,FamilyThirteen13.data.form x=canonicalForm false x) ∧
    (∀ x≠0,FamilyThirteen13.data.mass x=FamilyThirteen13.data.geometricHeight (canonicalZ 1 (rootRep 1 4)) x):=by decide +kernel

theorem fixed_FamilyThirteen14 :
    (∀ x:Word 6,FamilyThirteen14.data.form x=canonicalForm false x) ∧
    (∀ x≠0,FamilyThirteen14.data.mass x=FamilyThirteen14.data.geometricHeight (canonicalZ 1 (rootRep 1 5)) x):=by decide +kernel

theorem no_singular_thirteen {C:BinaryCode 57} (D:Chart C 6 2) (T:ExcessEvaluation D 6)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤42) (b11:11≤Binary60.lines C Finset.univ)
    (m:D.nConst=13) (s:D.qBase D.markSum=0) (ns:D.markSum≠0) (Q:Word 6→F)
    (par:∀ x,2∣wt (T.eval x)) (dim:Module.finrank F T.eval.range=5)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 6 x):False :=by
  obtain ⟨H⟩:=D.six_aux_singular_kernel_rank_five hk hd ev hf hi br hr empty 6 (by decide) (by decide) m ns s T Q par dim law
  obtain ⟨E,p,n,pq,hp,q,z⟩:=H.normalized_singular hk hd ev hf hi br hr empty 1 m ns s Q par law
  obtain ⟨i,b,A,f,z'⟩:=root_models D 1 E p n pq hp q z
  fin_cases i
  · have form (x:Word 6):D.qBase (A x)=FamilyThirteen09.data.form x:=(f x).trans (fixed_FamilyThirteen09.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyThirteen09.data A (canonicalZ 1 (rootRep 1 0))
      form z' fixed_FamilyThirteen09.2 hk ev br hr m
    exact FamilyThirteen09.no_model M hk hd ev hf hi br hr empty m top b11 (a ▸ form)
  · have form (x:Word 6):D.qBase (A x)=FamilyThirteen10.data.form x:=(f x).trans (fixed_FamilyThirteen10.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyThirteen10.data A (canonicalZ 1 (rootRep 1 1))
      form z' fixed_FamilyThirteen10.2 hk ev br hr m
    exact FamilyThirteen10.no_model M hk hd ev hf hi br hr empty m top b11 (a ▸ form)
  · have form (x:Word 6):D.qBase (A x)=FamilyThirteen11.data.form x:=(f x).trans (fixed_FamilyThirteen11.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyThirteen11.data A (canonicalZ 1 (rootRep 1 2))
      form z' fixed_FamilyThirteen11.2 hk ev br hr m
    exact FamilyThirteen11.no_model M hk hd ev hf hi br hr empty m top b11 (a ▸ form)
  · have form (x:Word 6):D.qBase (A x)=FamilyThirteen12.data.form x:=(f x).trans (fixed_FamilyThirteen12.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyThirteen12.data A (canonicalZ 1 (rootRep 1 3))
      form z' fixed_FamilyThirteen12.2 hk ev br hr m
    exact FamilyThirteen12.no_model M hk hd ev hf hi br hr empty m top b11 (a ▸ form)
  · have form (x:Word 6):D.qBase (A x)=FamilyThirteen13.data.form x:=(f x).trans (fixed_FamilyThirteen13.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyThirteen13.data A (canonicalZ 1 (rootRep 1 4))
      form z' fixed_FamilyThirteen13.2 hk ev br hr m
    exact FamilyThirteen13.no_model M hk hd ev hf hi br hr empty m top b11 (a ▸ form)
  · have form (x:Word 6):D.qBase (A x)=FamilyThirteen14.data.form x:=(f x).trans (fixed_FamilyThirteen14.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyThirteen14.data A (canonicalZ 1 (rootRep 1 5))
      form z' fixed_FamilyThirteen14.2 hk ev br hr m
    exact FamilyThirteen14.no_model M hk hd ev hf hi br hr empty m top b11 (a ▸ form)

end Binary57.Chart.SixSingRankFive
