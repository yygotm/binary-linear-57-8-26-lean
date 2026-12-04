import Binary57.OddFifteenPrice

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic LocalPrices
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000

theorem no_odd_fifteen {C:BinaryCode 57} {D:Chart C 6 2}
    {T:ExcessEvaluation D 8} {L:Submodule F (Word 6)} (H:ModelInput T L)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤42) (b11:11≤Binary60.lines C Finset.univ)
    (m:D.nConst=15) (ns:D.markSum≠0) (s:D.qBase D.markSum=1) (inj:Function.Injective T.eval)
    (Q:L→F) (dim:Module.finrank F L=4) (deg:degreeLE 2 Q) (qz:Q 0=0) (g:(∑ x:L,sign (Q x))=4)
    (inc:∀ i:Fin 8,(∑ x:L,if Q x=1 then ((T.eval x.val i).val:ℤ) else 0)=
                if ∃ x:L,T.eval x.val i=1 then 4 else 0)
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (lawL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks 7 p.val)
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks 7 p):False:=by
  obtain ⟨p,pv,w6,q0⟩:=H.odd_mass_inside hk ev br hi hr empty inj 2 Q lawL lawO ns s
  obtain ⟨X,iv⟩:=H.positive_partition Q dim deg qz g inc
  obtain ⟨t,patterns,counts,good,_⟩:=
    H.fifteen_count_pattern Q hk ev br hi hr empty qz X iv p pv w6 q0 par lawL lawO
  have transport (a b:Word 8) (K:CanonicalInput T L a b) (e:Equiv.Perm (Fin 8))
      (eq:∀ x:L,K.value x=Cost.permute e (H.value x)):
      oddSpace a b (K.value p) ∧ wt (K.value p)=6 ∧ K.value p∉(H.positive Q).image (Cost.permute e) ∧
      ∀ x∈(H.positive Q).image (Cost.permute e),oddSpace a b x∧(wt x=4∨wt x=6):=by
    refine ⟨(K.value_mem _).mp ⟨p,rfl⟩,(K.value_weight p).trans ((H.value_weight p).symm.trans w6),?_,?_⟩
    · intro h
      obtain ⟨y,ym,ey⟩:=Finset.mem_image.mp h
      have y0: y=H.value p:=(Cost.permute e).injective (ey.trans (eq p))
      rw [y0,H.positive_iff Q p] at ym
      exact zero_ne_one (q0.symm.trans ym)
    · intro x xm
      obtain ⟨y,ym,rfl⟩:=Finset.mem_image.mp xm
      obtain ⟨z,zz,rfl⟩:=Finset.mem_image.mp ym
      have e0:=((K.value_mem _).mp ⟨z,rfl⟩)
      rw [eq] at e0
      exact ⟨e0,by rw [permute_weight]; exact good _ ((H.positive_iff Q z).mpr (Finset.mem_filter.mp zz).2)⟩
  have finalize {n k:ℕ} (a b R:Word 8) (Ω:Finset (Word 8)) (S:ScalarFamily n k) (size:S.h=7)
      (K:CanonicalInput T L a b) (e:Equiv.Perm (Fin 8))
      (eq:∀ x:L,K.value x=Cost.permute e (H.value x))
      (u:Equiv.Perm (Fin 8)) (fix:Cost.permute u firstThree=firstThree)
      (tr:∀ x,twoChecks a b x↔twoChecks a b (Cost.permute u x))
      (star:Cost.permute u (K.value p)=R)
      (all:((H.positive Q).image (Cost.permute e)).image (Cost.permute u)=Ω)
      (price:(∀ x,S.form x=oddQ a b x) ∧
        (∀ x≠0,S.mass x=S.geometricHeight (oddMarks a b Ω R true true) x))
      (out:∀ M:MassModel D S.mass,(∀ x:Word 6,D.qBase (M.coord x)=S.form x)→False):False:=by
    obtain ⟨J,j⟩:=K.relabel u fix tr
    have rst:J.value p=R:=(j p).trans star
    have origin (x:L):Q x=1↔(J.value x∈Ω↔true=true):=by
      simp only [eq_self,iff_true]
      rw [←all,j,eq]
      constructor
      · intro h
        exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨_,(H.positive_iff Q x).mpr h,rfl⟩,rfl⟩
      · intro h
        obtain ⟨y,ym,ey⟩:=Finset.mem_image.mp h
        obtain ⟨z,zm,ez⟩:=Finset.mem_image.mp ym
        have e0:= (Cost.permute e).injective (ez.trans ((Cost.permute u).injective ey))
        exact (H.positive_iff Q x).mp (e0 ▸ zm)
    obtain ⟨f,z⟩:=J.model_marks ev hf hi hr 7 Q Ω p pv true true (by decide) origin par lawL lawO
    rw [rst] at z
    have form (x:Word 6):D.qBase (J.E x)=S.form x:=(f x).trans (price.1 x).symm
    obtain ⟨M,q⟩:=family_mass S J.E (oddMarks a b Ω R true true) form z price.2 hk ev br hr (by rw [size]; exact m)
    exact out M (q ▸ form)
  have free (b:Bool)
      (c0:shortCounts (blockEmbed H.u) (blockEmbed H.v) 0=shortCounts (freeA b) (freeB b) 0)
      (c1:longCounts (blockEmbed H.u) (blockEmbed H.v) 0=longCounts (freeA b) (freeB b) 0)
      (p0:(pairs (shortCounts (blockEmbed H.u) (blockEmbed H.v))
        (longCounts (blockEmbed H.u) (blockEmbed H.v))).Perm
          (pairs (shortCounts (freeA b) (freeB b)) (longCounts (freeA b) (freeB b))))
      (t1:t=1) {n k:ℕ} (S:ScalarFamily n k) (size:S.h=7)
      (price:(∀ x,S.form x=oddQ (freeA b) (freeB b) x) ∧
        (∀ x≠0,S.mass x=S.geometricHeight (oddMarks (freeA b) (freeB b) (freeOmega b) (freeSix b 0) true true) x))
      (out:∀ M:MassModel D S.mass,(∀ x:Word 6,D.qBase (M.coord x)=S.form x)→False):False:=by
    obtain ⟨K,e,eq⟩:=H.normalized_labels (freeA b) (freeB b) c0 c1 p0
    obtain ⟨sp,w,r,all⟩:=transport (freeA b) (freeB b) K e eq
    obtain ⟨u,fix,tr,s',all'⟩:=free_geometry (X.permuted e) b (K.value p) sp w r all (fun c=>by
      rw [X.permuted_counts,counts,t1]; decide)
    exact finalize _ _ _ _ S size K e eq u fix tr s' all' price out
  have graph (b:Bool)
      (c0:shortCounts (blockEmbed H.u) (blockEmbed H.v) 0=shortCounts (graphA b) (graphB b) 0)
      (c1:longCounts (blockEmbed H.u) (blockEmbed H.v) 0=longCounts (graphA b) (graphB b) 0)
      (p0:(pairs (shortCounts (blockEmbed H.u) (blockEmbed H.v))
        (longCounts (blockEmbed H.u) (blockEmbed H.v))).Perm
          (pairs (shortCounts (graphA b) (graphB b)) (longCounts (graphA b) (graphB b))))
      (t0:t=0) {n k:ℕ} (S:ScalarFamily n k) (size:S.h=7)
      (price:(∀ x,S.form x=oddQ (graphA b) (graphB b) x) ∧
        (∀ x≠0,S.mass x=S.geometricHeight (oddMarks (graphA b) (graphB b) (graphOmega b) (sixWord b 0) true true) x))
      (out:∀ M:MassModel D S.mass,(∀ x:Word 6,D.qBase (M.coord x)=S.form x)→False):False:=by
    obtain ⟨K,e,eq⟩:=H.normalized_labels (graphA b) (graphB b) c0 c1 p0
    obtain ⟨sp,w,r,all⟩:=transport (graphA b) (graphB b) K e eq
    obtain ⟨u,fix,tr,s',all'⟩:=graph_image (X.permuted e) b (K.value p) sp w r all (fun c=>by
      rw [X.permuted_counts,counts,t0]; decide)
    exact finalize _ _ _ _ S size K e eq u fix tr s' all' price out
  rcases patterns with a|a|a|a|a
  · exact free false a.1 (a.2.1) ((free_counts.2.2 false).symm ▸ a.2.2.1) a.2.2.2.2
      FamilyFifteen00.data (by decide) fixed_fifteen00 (fun M=>FamilyFifteen00.no_model M hk hd ev hf hi br hr empty m top b11)
  · exact free true a.1 (a.2.1) ((free_counts.2.2 true).symm ▸ a.2.2.1) a.2.2.2.2
      FamilyFifteen01.data (by decide) fixed_fifteen01 (fun M=>FamilyFifteen01.no_model M hk hd ev hf hi br hr empty m top b11)
  · exact graph false (a.1.trans common_counts.1.symm) (a.2.1.trans common_counts.2.1.symm)
      (common_counts.2.2.symm ▸ a.2.2.1) a.2.2.2.2
      FamilyFifteen02.data (by decide) fixed_fifteen02 (fun M=>FamilyFifteen02.no_model M hk hd ev hf hi br hr empty m top b11)
  · exact graph true (a.1.trans star_counts.1.symm) (a.2.1.trans star_counts.2.1.symm)
      (star_counts.2.2.symm ▸ a.2.2.1) a.2.2.2.2
      FamilyFifteen03.data (by decide) fixed_fifteen03 (fun M=>FamilyFifteen03.no_model M hk hd ev hf hi br hr empty m top b11)
  · obtain ⟨K,e,eq⟩:=H.normalized_labels lastA lastB (a.1.trans last_counts.1.symm)
      (a.2.1.trans last_counts.2.1.symm) (last_counts.2.2.symm ▸ a.2.2.1)
    obtain ⟨_,_,_,all⟩:=transport lastA lastB K e eq
    let Y:=X.permuted e
    have nowhere (c:Bool) (i:Fin 3):wt (Y.rows c i)≠6:=by
      have z:=counts c
      rw [a.2.2.2.2] at z
      intro k
      have pos:0<((Finset.univ:Finset (Fin 3)).filter (fun j=>wt (Y.rows c j)=6)).card:=
        Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩⟩
      change 0<((Finset.univ:Finset (Fin 3)).filter (fun j=>wt ((X.permuted e).rows c j)=6)).card at pos
      rw [X.permuted_counts,z] at pos
      omega
    apply last_impossible Y
    intro x mem
    obtain ⟨sp,w⟩:=all x mem
    refine ⟨sp,w.resolve_right ?_⟩
    intro k
    have a:=mem
    change x∈(H.positive Q).image (Cost.permute e) at a
    rw [Y.images] at a
    rcases Finset.mem_union.mp a with ch|ch
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ch
      exact nowhere false i k
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ch
      exact nowhere true i k

end Binary57.EightOdd
