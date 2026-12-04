import Binary57.OddThirteenPrice

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem no_odd_thirteen {C:BinaryCode 57} {D:Chart C 6 2}
    {T:ExcessEvaluation D 8} {L:Submodule F (Word 6)} (H:ModelInput T L)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤42) (b11:11≤Binary60.lines C Finset.univ)
    (m:D.nConst=13) (ns:D.markSum≠0) (s:D.qBase D.markSum=1) (inj:Function.Injective T.eval)
    (Q:L→F) (dim:Module.finrank F L=4) (deg:degreeLE 2 Q) (qz:Q 0=0) (g:(∑ x:L,sign (Q x))= -4)
    (inc:∀ i:Fin 8,(∑ x:L,if Q x=0 then ((T.eval x.val i).val:ℤ) else 0)=2)
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (lawL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks 6 p.val)
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks 6 p):False:=by
  obtain ⟨p,pv,w2,q1⟩:=H.odd_mass_inside hk ev br hi hr empty inj 1 Q lawL lawO ns s
  have pg:p≠0:=fun e=>ns (pv.symm.trans (congrArg Subtype.val e))
  have G:=H.frame_properties Q dim deg qz g inc
  have patterns:=H.thirteen_count_pattern Q hk ev br hi hr empty dim G p pv ns w2 q1 par lawL lawO
  have recover (a b:Word 8) (K:CanonicalInput T L a b) (e:Equiv.Perm (Fin 8))
      (eq:∀ x:L,K.value x=Cost.permute e (H.value x)):
      ModelInput.FrameProperties (K.gamma Q) ∧
      oddSpace a b (K.value p) ∧ wt (K.value p)=2 ∧ K.value p∉K.gamma Q ∧
      (∀ x,oddSpace a b x→wt x=2→x≠K.value p→x∈K.gamma Q) ∧
      (∀ x∈K.gamma Q,oddSpace a b x∧(wt x=2∨wt x=4)):=by
    have w (x:L):wt (K.value x)=wt (H.value x):=(K.value_weight x).trans (H.value_weight x).symm
    refine ⟨(K.gamma_align Q H e eq).symm ▸ G.permute e,(K.value_mem _).mp ⟨p,rfl⟩,(w p).trans w2,
      fun h=>zero_ne_one (((K.gamma_iff Q p).mp h).2.symm.trans q1),?_,?_⟩
    · intro x xmem w0 ne
      obtain ⟨y,rfl⟩:=(K.value_mem _).mpr xmem
      have n:y≠0:=fun a=>by rw [a,map_zero,show wt (0:Word 8)=0 by decide] at w0; omega
      have k:y.val≠D.markSum:=fun e=>ne (congrArg K.value (Subtype.ext (e.trans pv.symm)))
      have e:Q y=0:=(H.odd_nonsingular_weights hk ev br hi hr empty 1 Q par lawL lawO y k).1 ((w y).symm.trans w0)
      exact (K.gamma_iff Q y).mpr ⟨n,e⟩
    · intro x mem
      obtain ⟨y,ym,rfl⟩:=Finset.mem_image.mp mem
      obtain ⟨n,e⟩:=(Finset.mem_filter.mp ym).2
      refine ⟨(K.value_mem _).mp ⟨y,rfl⟩,?_⟩
      rw [w]
      have not0:wt (H.value y)≠0:=fun z=>n (H.value_inj ((hammingNorm_eq_zero.mp z).trans H.value.map_zero.symm))
      have k:y.val≠D.markSum:=fun k=>zero_ne_one (e.symm.trans ((congrArg Q (Subtype.ext (k.trans pv.symm))).trans q1))
      rcases (H.odd_inside_weights y).resolve_left not0 with a|a|a
      · exact Or.inl a
      · exact Or.inr a
      · exact False.elim (zero_ne_one (e.symm.trans ((H.odd_nonsingular_weights hk ev br hi hr empty 1 Q par lawL lawO y k).2 a)))
  rcases patterns with com|star
  · obtain ⟨K,e,eq⟩:=H.normalized_labels commonA commonB (com.1.trans common_counts.1.symm)
      (com.2.1.trans common_counts.2.1.symm) (common_counts.2.2.symm ▸ com.2.2)
    obtain ⟨G,sp,w,notG,twos,all⟩:=recover commonA commonB K e eq
    obtain ⟨u,fp,tr,p0,p1,fr⟩:=thirteen_common_frame (K.gamma Q) G (K.value p)
      (common_three_pairs _ sp w) notG
      (fun x hx=>twos x (common_pairs_valid _ (Finset.mem_erase.mp hx).2).1
        (common_pairs_valid _ (Finset.mem_erase.mp hx).2).2 (Finset.mem_erase.mp hx).1) all
    obtain ⟨J,j⟩:=K.relabel u fp tr
    have rt:J.value p=K.value p:=(j p).trans p1
    have fr':J.gamma Q=common13Frame (K.value p):=(K.gamma_relabel Q J u j).trans fr
    have origin (x:L):Q x=1↔(J.value x∈insert 0 (common13Frame (K.value p))↔false=true):=
      (fr' ▸ J.gamma_origin Q qz x)
    obtain ⟨f,z⟩:=J.model_marks ev hf hi hr 6 Q (insert 0 (common13Frame (K.value p))) p pv false false
      (by decide) origin par lawL lawO
    rw [rt] at z
    rcases p0 with r|r
    · rw [r] at z
      have form (x:Word 6):D.qBase (J.E x)=FamilyThirteen00.data.form x:=(f x).trans (fixed_thirteen00.1 x).symm
      obtain ⟨M,q⟩:=family_mass FamilyThirteen00.data J.E
        (oddMarks commonA commonB (insert 0 (common13Frame shortPair)) shortPair false false)
        form z fixed_thirteen00.2 hk ev br hr m
      exact FamilyThirteen00.no_model M hk hd ev hf hi br hr empty m top b11 (q ▸ form)
    · rw [r] at z
      have form (x:Word 6):D.qBase (J.E x)=FamilyThirteen01.data.form x:=(f x).trans (fixed_thirteen01.1 x).symm
      obtain ⟨M,q⟩:=family_mass FamilyThirteen01.data J.E
        (oddMarks commonA commonB (insert 0 (common13Frame longPair1)) longPair1 false false)
        form z fixed_thirteen01.2 hk ev br hr m
      exact FamilyThirteen01.no_model M hk hd ev hf hi br hr empty m top b11 (q ▸ form)
  · obtain ⟨K,e,eq⟩:=H.normalized_labels starA starB (star.1.trans star_counts.1.symm)
      (star.2.1.trans star_counts.2.1.symm) (star_counts.2.2.symm ▸ star.2.2)
    obtain ⟨G,sp,w,notG,twos,all⟩:=recover starA starB K e eq
    obtain ⟨u,fp,tr,p1,fr⟩:=thirteen_star_frame (K.gamma Q) G (K.value p) sp w notG twos all
    obtain ⟨J,j⟩:=K.relabel u fp tr
    have rt:J.value p=starRoot:=(j p).trans p1
    have fr':J.gamma Q=starFrame:=(K.gamma_relabel Q J u j).trans fr
    have origin (x:L):Q x=1↔(J.value x∈insert 0 starFrame↔false=true):=fr' ▸ J.gamma_origin Q qz x
    obtain ⟨f,z⟩:=J.model_marks ev hf hi hr 6 Q (insert 0 starFrame) p pv false false
      (by decide) origin par lawL lawO
    rw [rt] at z
    have form (x:Word 6):D.qBase (J.E x)=FamilyThirteen02.data.form x:=(f x).trans (fixed_thirteen02.1 x).symm
    obtain ⟨M,q⟩:=family_mass FamilyThirteen02.data J.E (oddMarks starA starB (insert 0 starFrame) starRoot false false)
        form z fixed_thirteen02.2 hk ev br hr m
    exact FamilyThirteen02.no_model M hk hd ev hf hi br hr empty m top b11 (q ▸ form)

end Binary57.EightOdd
