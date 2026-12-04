import Binary57.SixSingOrbit
import Binary57.FamilyEleven05Close
import Binary57.FamilyEleven06Close
import Binary57.FamilyEleven07Close
import Binary57.FamilyEleven08Close

namespace Binary57.Chart.SixSingRankFive
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2650000

theorem fixed_FamilyEleven05 :
    (∀ x:Word 6,FamilyEleven05.data.form x=canonicalForm false x) ∧
    (∀ x≠0,FamilyEleven05.data.mass x=FamilyEleven05.data.geometricHeight (canonicalZ 0 (rootRep 0 0)) x):=by decide +kernel

theorem fixed_FamilyEleven06 :
    (∀ x:Word 6,FamilyEleven06.data.form x=canonicalForm false x) ∧
    (∀ x≠0,FamilyEleven06.data.mass x=FamilyEleven06.data.geometricHeight (canonicalZ 0 (rootRep 0 1)) x):=by decide +kernel

theorem fixed_FamilyEleven07 :
    (∀ x:Word 6,FamilyEleven07.data.form x=canonicalForm false x) ∧
    (∀ x≠0,FamilyEleven07.data.mass x=FamilyEleven07.data.geometricHeight (canonicalZ 0 (rootRep 0 2)) x):=by decide +kernel

theorem fixed_FamilyEleven08 :
    (∀ x:Word 6,FamilyEleven08.data.form x=canonicalForm false x) ∧
    (∀ x≠0,FamilyEleven08.data.mass x=FamilyEleven08.data.geometricHeight (canonicalZ 0 (rootRep 0 3)) x):=by decide +kernel

theorem no_singular_eleven {C:BinaryCode 57} (D:Chart C 6 2) (T:ExcessEvaluation D 6)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤42)
    (m:D.nConst=11) (s:D.qBase D.markSum=0) (ns:D.markSum≠0) (Q:Word 6→F)
    (par:∀ x,2∣wt (T.eval x)) (dim:Module.finrank F T.eval.range=5)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks 5 x):False :=by
  obtain ⟨H⟩:=D.six_aux_singular_kernel_rank_five hk hd ev hf hi br hr empty 5 (by decide) (by decide) m ns s T Q par dim law
  obtain ⟨E,p,n,pq,hp,q,z⟩:=H.normalized_singular hk hd ev hf hi br hr empty 0 m ns s Q par law
  obtain ⟨i,b,A,f,z'⟩:=root_models D 0 E p n pq hp q z
  fin_cases i
  · have form (x:Word 6):D.qBase (A x)=FamilyEleven05.data.form x:=(f x).trans (fixed_FamilyEleven05.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyEleven05.data A (canonicalZ 0 (rootRep 0 0))
      form z' fixed_FamilyEleven05.2 hk ev br hr m
    exact FamilyEleven05.no_model M hk hd ev hf hi br hr empty m top (a ▸ form)
  · have form (x:Word 6):D.qBase (A x)=FamilyEleven06.data.form x:=(f x).trans (fixed_FamilyEleven06.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyEleven06.data A (canonicalZ 0 (rootRep 0 1))
      form z' fixed_FamilyEleven06.2 hk ev br hr m
    exact FamilyEleven06.no_model M hk hd ev hf hi br hr empty m top (a ▸ form)
  · have form (x:Word 6):D.qBase (A x)=FamilyEleven07.data.form x:=(f x).trans (fixed_FamilyEleven07.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyEleven07.data A (canonicalZ 0 (rootRep 0 2))
      form z' fixed_FamilyEleven07.2 hk ev br hr m
    exact FamilyEleven07.no_model M hk hd ev hf hi br hr empty m top (a ▸ form)
  · have form (x:Word 6):D.qBase (A x)=FamilyEleven08.data.form x:=(f x).trans (fixed_FamilyEleven08.1 x).symm
    obtain ⟨M,a⟩:=family_mass FamilyEleven08.data A (canonicalZ 0 (rootRep 0 3))
      form z' fixed_FamilyEleven08.2 hk ev br hr m
    exact FamilyEleven08.no_model M hk hd ev hf hi br hr empty m top (a ▸ form)
  · exact (by decide : ¬ (4:ℕ)<4) (b rfl)
  · exact (by decide : ¬ (5:ℕ)<4) (b rfl)

end Binary57.Chart.SixSingRankFive
