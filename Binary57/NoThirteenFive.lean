import Binary57.ThirteenFiveReduction
import Binary57.ThirteenFivePrice

namespace Binary57.ThirteenFive
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic EightOdd LocalPrices NineQuotient28
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2650000

theorem no_five_thirteen {C:BinaryCode 57} {D:Chart C 6 2}
    (T:ExcessEvaluation D 8) (L:Submodule F (Word 6)) (Q:L→F)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤42) (b11:11≤Binary60.lines C Finset.univ)
    (m:D.nConst=13) (ns:D.markSum≠0) (aux:mass (D.auxG 6)=24)
    (dim:Module.finrank F L=4) (deg:degreeLE 2 Q) (qz:Q 0=0) (g:(∑ x:L,sign (Q x))= -4)
    (off:∀ i,D.auxG 6 (T.point i)=0)
    (dn:Module.finrank F T.eval.range=5) (even:∀ x,2∣wt (T.eval x))
    (ks:T.eval D.markSum=0)
    (ker:∀ x,T.eval x=0→x=0∨x=D.markSum∧6=6∧x∉L)
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (lawL:∀ x:L,x.val≠0→(wt (T.eval x.val):ℤ)=
      2*((D.qBase x.val).val:ℤ)+4*(Q x).val+4*D.signedMarks 6 x.val)
    (lawO:∀ x∉L,(wt (T.eval x):ℤ)=2+2*((D.qBase x).val:ℤ)+4*D.signedMarks 6 x):False:=by
  obtain ⟨p,form,plane,frame⟩:=eval_rank_five D T L Q hk ev hf hi br hr empty m ns aux dim deg qz g off dn even ker par lawL lawO
  let A:Word 6→ₗ[F] Word 8:=(Cost.permute p).toLinearMap.comp T.eval
  obtain ⟨R,J,r,j,r0,eval,inL,quad⟩:=lift_coordinates D T L ev hr dim ns p even ks par A rfl form plane
  let E:=splitFourTwo.trans J
  have er:E rankFiveRoot=D.markSum:=by
    change J (splitFourTwo rankFiveRoot)=D.markSum
    rw [show splitFourTwo rankFiveRoot=(unit 2 0,0) by decide]
    exact r0
  have formQ (x:Word 6):D.qBase (E x)=rankFiveForm x:=quad _ _
  have w (x:Word 6):wt (T.eval (E x))=wt (rankFiveEval x):=by
    have q:=eval (splitFourTwo x).1 (splitFourTwo x).2
    change (Cost.permute p) (T.eval (E x))=rankFiveEval x at q
    rw [←q,permute_weight]
  have root (x:Word 6):E x=D.markSum↔x=rankFiveRoot:=
    ⟨fun e=>E.injective (e.trans er.symm),fun e=>e ▸ er⟩
  have injective (x y:L) (e:A x.val=A y.val):x=y:=by
    have z:T.eval (x.val-y.val)=0:=by
      change Cost.permute p (T.eval x.val)=Cost.permute p (T.eval y.val) at e
      rw [map_sub,(Cost.permute p).injective e,sub_self]
    have xo:= (ker _ z).resolve_right (fun e=>e.2.2 (L.sub_mem x.property y.property))
    exact Subtype.ext (sub_eq_zero.mp xo)
  have plane_bit (x:Word 4):Q (R x)=0↔x=0∨encodePlane x∈canonicalGamma:=by
    have z:encodePlane x∈canonicalGamma↔R x≠0∧Q (R x)=0:=by
      rw [←frame,←r]
      exact gamma_iff (A.comp L.subtype) injective Q (R x)
    exact ⟨fun h=>by
      by_cases a:x=0
      · exact Or.inl a
      · exact Or.inr (z.mpr ⟨R.map_ne_zero_iff.mpr a,h⟩),
      fun h=>h.elim (fun e=>by rw [e,map_zero,qz]) (fun e=>(z.mp e).2)⟩
  have mark (x:Word 6):D.planeMarkMass (E x)=if x∈rankFiveMarks then 1 else 0:=by
    by_cases n:x=0
    · rw [n,map_zero,D.no_origin_mark hr hf]
      simp [rankFiveMarks]
    have ex:E x≠0:=E.map_ne_zero_iff.mpr n
    have t:=D.aux24_recover_marks T L Q 6 lawL lawO (E x) ex
    rw [w,formQ,if_congr (root x) rfl rfl,show eps 6= -1 by decide] at t
    let z:=splitFourTwo x
    have zl:E x∈L↔z.1=0:=inL _ _
    have bit (a:E x∈L):(4:ℤ)*(Q ⟨E x,a⟩).val=(if z.2=0∨encodePlane z.2∈canonicalGamma then 0 else 4):=by
      have z0:=zl.mp a
      have e:E x=(R z.2).val:=by
        change J (z.1,z.2)=_
        rw [z0,j]
      rw [show (⟨E x,a⟩:L)=R z.2 from Subtype.ext e]
      rcases Binary60.Low.bitCases (Q (R z.2)) with e0|e1
      · rw [e0,ZMod.val_zero,if_pos ((plane_bit _).mp e0)]
        decide
      · rw [e1,ZMod.val_one,if_neg (fun r=>zero_ne_one (((plane_bit _).mpr r).symm.trans e1))]
        decide
    have tt:4*D.planeMarkMass (E x)=rankFiveFormula x:=by
      dsimp only [rankFiveFormula]
      change _=(wt (rankFiveEval x):ℤ)-2*(rankFiveForm x).val-
        (if z.1=0 then (if z.2=0∨encodePlane z.2∈canonicalGamma then 0 else 4) else 2)+
        4*(if x=rankFiveRoot then 1 else 0)
      by_cases a:E x∈L
      · rw [dif_pos a,bit a] at t
        rw [if_pos (zl.mp a)]
        linarith
      · rw [dif_neg a] at t
        rw [if_neg (fun h=>a (zl.mpr h))]
        linarith
    have iff:x∈rankFiveMarks↔rankFiveFormula x=4:=by simp [rankFiveMarks,n]
    rw [if_congr iff rfl rfl]
    rcases D.mark_mass_is_bit hi hr (E x) with a|a
    · rw [a,mul_zero] at tt
      rw [a,if_neg (fun r=>by omega)]
    · rw [a,mul_one] at tt
      rw [a,if_pos tt.symm]
  have fp (x:Word 6):D.qBase (E x)=FamilyThirteen03.data.form x:=(formQ x).trans (rank_five_values.1 x).symm
  obtain ⟨M,e⟩:=family_mass FamilyThirteen03.data E rankFiveMarks fp mark rank_five_values.2 hk ev br hr m
  exact FamilyThirteen03.no_model M hk hd ev hf hi br hr empty m top b11 (e ▸ fp)

end Binary57.ThirteenFive
