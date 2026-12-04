import Binary57.ThirteenFiveCanonical

namespace Binary57.ThirteenFive
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic EightOdd
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

theorem cover_complement (U R:Submodule F (Word 8)) (u:Module.finrank F U=4)
    (r:Module.finrank F R=5) (sub:U≤R) (wR:maskW∈R) (noW:maskW∉U):
    ∀ x∈R,x∈U∨x+maskW∈U:=by
  let V:=Submodule.span F ({maskW}:Set (Word 8))
  have hV:V≤R:=Submodule.span_le.mpr (by simpa using wR)
  have vn:maskW≠0:=by decide
  have dV:Module.finrank F V=1:=finrank_span_singleton vn
  have dis:Disjoint U V:=by
    rw [Submodule.disjoint_def]
    intro x xu xv
    obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp xv
    rcases Binary60.Low.bitCases a with r|r
    · rw [r,zero_smul]
    · rw [r,one_smul] at xu
      exact False.elim (noW xu)
  have total:U⊔V=R:=by
    apply Submodule.eq_of_le_of_finrank_le (sup_le sub hV)
    have z:=Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [dis.eq_bot,finrank_bot,add_zero,u,dV] at z
    rw [r,z]
  intro x xr
  obtain ⟨a,au,b,bv,e⟩:=Submodule.mem_sup.mp (show x∈U⊔V from total.symm ▸ xr)
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp bv
  rcases Binary60.Low.bitCases c with z|z
  · rw [z,zero_smul,add_zero] at e
    exact Or.inl (e ▸ au)
  · rw [z,one_smul] at e
    refine Or.inr ?_
    rw [←e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact au

theorem frame_pair {Γ:Finset (Word 8)} (G:ModelInput.FrameProperties Γ)
    (w:∀ x∈Γ,wt x=2∨wt x=4):
    (Γ.filter (fun x=>wt x=2)).card=2:=by
  have e (x:Word 8) (m:x∈Γ):(wt x:ℤ)=4-2*(if wt x=2 then 1 else 0):=by
    rcases w x m with a|a <;> rw [a] <;> decide
  have h:=Finset.sum_congr (s₁:=Γ) rfl e
  rw [G.weight,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,
    Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,G.size] at h
  omega

theorem image_normal_form (A:Word 6→ₗ[F] Word 8) {L:Submodule F (Word 6)} (Q:L→F)
    (inj:Function.Injective (A.comp L.subtype)) (dim:Module.finrank F L=4)
    (dimR:Module.finrank F A.range=5)
    (range:∀ x:Word 8,x∈A.range↔fiveSpace x)
    (noW:maskW∉(A.comp L.subtype).range) (G:ModelInput.FrameProperties (gamma (A.comp L.subtype) Q))
    (w:∀ x∈gamma (A.comp L.subtype) Q,wt x=2∨wt x=4)
    (two:∀ x:(A.comp L.subtype).range,wt x.val=2→x.val∈gamma (A.comp L.subtype) Q):
    ∃ p:Equiv.Perm (Fin 8),
      (∀ x:Word 8,x∈A.range↔fiveSpace (Cost.permute p x)) ∧
      (∀ x:Word 8,x∈(A.comp L.subtype).range↔planeShape (Cost.permute p x)) ∧
      (gamma (A.comp L.subtype) Q).image (Cost.permute p)=canonicalGamma:=by
  let Γ:=gamma (A.comp L.subtype) Q
  let U:Submodule F (Word 8):=(A.comp L.subtype).range
  have ins:∀ x∈Γ,x∈U:=fun x xm=>by
    obtain ⟨v,_,e⟩:=Finset.mem_image.mp xm
    exact ⟨v,e⟩
  have coverU:U≤A.range:=fun x ⟨v,h⟩=>⟨v.val,h⟩
  let S:=Γ.filter (fun x=>wt x=2)
  have card:S.card=2:=frame_pair G w
  obtain ⟨x,y,xy,eq⟩:=Finset.card_eq_two.mp card
  have mh (x:Word 8) (m:x∈S):x∈Γ∧wt x=2:=Finset.mem_filter.mp m
  have xS:x∈S:=eq.symm ▸ Finset.mem_insert_self _ _
  have yS:y∈S:=eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨i,rfl⟩:=indexed_twos x ((range _).mp (coverU (ins _ (mh _ xS).1))) (mh _ xS).2
  obtain ⟨j,rfl⟩:=indexed_twos y ((range _).mp (coverU (ins _ (mh _ yS).1))) (mh _ yS).2
  have z:=twice_type G noW ins (fun x m w=>two ⟨x,m⟩ w) i j (fun h=>xy (congrArg twosWord h)) (mh _ xS).1 (mh _ yS).1
  obtain ⟨p,fp,wp,tp⟩:=normalize_twos i j z
  let V:=Cost.permute p
  let U1:=U.map V.toLinearMap
  let R1:=A.range.map V.toLinearMap
  have U1R:U1≤R1:=fun x ⟨y,ym,e⟩=>⟨y,coverU ym,e⟩
  have range1 (x:Word 8):x∈R1↔fiveSpace x:=by
    constructor
    · rintro ⟨y,m,rfl⟩
      exact (fp y).mp ((range y).mp m)
    · intro x0
      obtain ⟨y,rfl⟩:=V.surjective x
      exact ⟨y,(range y).mpr ((fp y).mpr x0),rfl⟩
  have noW1:maskW∉U1:=fun h=>by
    obtain ⟨y,ym,e⟩:=h
    exact noW (V.injective (e.trans wp.symm) ▸ ym)
  have u1:Module.finrank F U1=4:=by
    calc
      Module.finrank F U1=Module.finrank F U:=(Submodule.equivMapOfInjective V.toLinearMap V.injective U).finrank_eq.symm
      _=4:=(LinearEquiv.ofInjective (A.comp L.subtype) inj).finrank_eq.symm.trans dim
  have r1:Module.finrank F R1=5:=
    (Submodule.equivMapOfInjective V.toLinearMap V.injective A.range).finrank_eq.symm.trans dimR
  have one:maskP∈U1∧maskD∈U1:=by
    have a:twosWord i∈U:=ins _ (mh _ xS).1
    have b:twosWord j∈U:=ins _ (mh _ yS).1
    rcases tp with ⟨p1,p2⟩|⟨p1,p2⟩
    · exact ⟨⟨_,a,p1⟩,⟨_,b,p2⟩⟩
    · exact ⟨⟨_,b,p2⟩,⟨_,a,p1⟩⟩
  have only (x:Word 8) (m:x∈U1) (w0:wt x=2):x=maskP∨x=maskD:=by
    obtain ⟨y,ym,rfl⟩:=m
    have y2:wt y=2:=(permute_weight _ _).symm.trans w0
    have yS:y∈S:=Finset.mem_filter.mpr ⟨two ⟨y,ym⟩ y2,y2⟩
    rw [eq] at yS
    have z:y=twosWord i∨y=twosWord j:=by simpa only [Finset.mem_insert,Finset.mem_singleton] using yS
    rcases tp with ⟨p1,p2⟩|⟨p1,p2⟩
    · exact z.elim (fun h=>Or.inl (h ▸ p1)) (fun h=>Or.inr (h ▸ p2))
    · exact z.elim (fun h=>Or.inr (h ▸ p1)) (fun h=>Or.inl (h ▸ p2))
  obtain ⟨q,fq,wq,Ueq⟩:=complement_coordinate U1 u1 (fun x m=>(range1 x).mp (U1R m)) noW1 one.1 one.2 only
    (fun x m=>cover_complement U1 R1 u1 r1 U1R ((range1 _).mpr (by decide)) noW1 x ((range1 _).mpr m))
  let W:=Cost.permute q
  let Γ2:Finset (Word 8):=(Γ.image V).image W
  have G2:ModelInput.FrameProperties Γ2:=(G.permute p).permute q
  have pair:maskP∈Γ2∧maskD∈Γ2:=by
    have fix : ∀ x:Word 8,planeShape x→wt x=2→x=maskP∨x=maskD:=by decide +kernel
    have a1:W maskP∈Γ2:=by
      apply Finset.mem_image.mpr
      refine ⟨maskP,?_,rfl⟩
      exact tp.elim (fun e=>Finset.mem_image.mpr ⟨_,(mh _ xS).1,e.1⟩)
        (fun e=>Finset.mem_image.mpr ⟨_,(mh _ yS).1,e.2⟩)
    have a2:W maskD∈Γ2:=by
      apply Finset.mem_image.mpr
      refine ⟨maskD,?_,rfl⟩
      exact tp.elim (fun e=>Finset.mem_image.mpr ⟨_,(mh _ yS).1,e.2⟩)
        (fun e=>Finset.mem_image.mpr ⟨_,(mh _ xS).1,e.1⟩)
    have a:=fix _ ((Ueq _).mp one.1) ((permute_weight _ _).trans (by decide))
    have b:=fix _ ((Ueq _).mp one.2) ((permute_weight _ _).trans (by decide))
    rcases a with a|a <;> rcases b with b|b
    · exact False.elim ((by decide : maskP≠maskD) (W.injective (a.trans b.symm)))
    · exact ⟨a ▸ a1,b ▸ a2⟩
    · exact ⟨b ▸ a2,a ▸ a1⟩
    · exact False.elim ((by decide : maskP≠maskD) (W.injective (a.trans b.symm)))
  have shape (x:Word 8) (m:x∈Γ2):planeShape x∧(wt x=2∨wt x=4):=by
    obtain ⟨y,ym,rfl⟩:=Finset.mem_image.mp m
    obtain ⟨z,zm,rfl⟩:=Finset.mem_image.mp ym
    refine ⟨(Ueq _).mp ⟨z,ins z zm,rfl⟩,?_⟩
    rw [show wt (W (V z))=wt z from (permute_weight _ _).trans (permute_weight _ _)]
    exact w z zm
  obtain ⟨r,fr,fr',wr,eqR⟩:=canonical_frame Γ2 G2 pair.1 pair.2 shape
  let p':Equiv.Perm (Fin 8):=(r.trans q).trans p
  refine ⟨p',fun x=>(((range x).trans (fp x)).trans (fq (V x))).trans (fr' (W (V x))),fun x=>?_,?_⟩
  · have ep:x∈U↔V x∈U1:=⟨fun m=>⟨x,m,rfl⟩,fun ⟨y,ym,e⟩=>V.injective e ▸ ym⟩
    exact (ep.trans (Ueq (V x))).trans (fr (W (V x)))
  · simp only [Γ2,Finset.image_image] at eqR
    exact eqR

end Binary57.ThirteenFive
