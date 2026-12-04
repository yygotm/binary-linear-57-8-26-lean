import Binary57.NineZeroPairsAxes
namespace Binary57.NineZero.NineChart.PairsWitt
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates PairsAxes
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2300000

variable {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9}
  {H:NineChart D m} {large:H.kind=3} (J:H.PairsWitt large)

noncomputable def g : Word 4 := (J.pos (pair2223 0 0)).2+(J.pos (pair2223 0 1)).2

theorem external_sum (hr:Module.finrank F (radical C)=2) (i:Fin 3):
    (J.pos (pair2223 i 0)).2+(J.pos (pair2223 i 1)).2=J.g :=by
  have h:=H.blockPoint_eq hr (i.castLE (by decide)) 0
  rw [H.block_sum2223 large i,show (0:Fin 4)=(0:Fin 3).castLE (by decide) from rfl,
    H.block_sum2223 large 0] at h
  simpa only [map_add,Prod.snd_add,pos,mark,g] using congrArg (fun x=>(J.E.symm (H.E.symm x)).2) h

theorem internal_sum (hr:Module.finrank F (radical C)=2):
    (J.pos (right3 0)).2+(J.pos (right3 1)).2+(J.pos (right3 2)).2=J.g :=by
  have h:=H.blockPoint_eq hr 3 0
  rw [H.triple_sum2223 large,show (0:Fin 4)=(0:Fin 3).castLE (by decide) from rfl,H.block_sum2223 large 0] at h
  simpa only [map_add,Prod.snd_add,pos,mark,g] using congrArg (fun x=>(J.E.symm (H.E.symm x)).2) h

theorem external_inj (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C))
    (hr:Module.finrank F (radical C)=2):
    Function.Injective (fun u:Fin 3×Fin 2=>(J.pos (pair2223 u.1 u.2)).2) :=by
  intro a b e
  apply pair2223_injective
  apply H.mark_injective hi hr
  apply J.E.symm.injective
  exact Prod.ext ((J.pos_external ev hr _ _).trans (J.pos_external ev hr _ _).symm) e

private theorem pos_form (i:Fin 9):
    D.qBase (H.mark i)=Chart.anis (J.pos i).1+hyp4 (J.pos i).2:=by
  have e:=J.form (J.pos i).1 (J.pos i).2
  change D.qBase (J.E (J.E.symm (H.mark i)))=_ at e
  rwa [J.E.apply_symm_apply] at e

theorem external_quad (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (i:Fin 3) (j:Fin 2):
    hyp4 (J.pos (pair2223 i j)).2=0:=by
  have h:=J.pos_form (pair2223 i j)
  rw [show D.qBase (H.mark (pair2223 i j))=0 from H.point_singular hk ev br hr empty _,J.pos_external ev hr,
    show Chart.anis 0=0 by decide,zero_add] at h
  exact h.symm

theorem internal_quad (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (i:Fin 3):
    hyp4 (J.pos (right3 i)).2=1:=by
  have h:=J.pos_form (right3 i)
  have q : ∀ p:Plane,p≠0→Chart.anis p=1:=by decide
  rw [show D.qBase (H.mark (right3 i))=0 from H.point_singular hk ev br hr empty _,q _ (J.pos_internal ev hr i)] at h
  exact (by decide : ∀ a:F,0=1+a→a=1) _ h

private theorem external_ne (ev:∀ x:C,2∣wt x.val) (hf:full C) (hr:Module.finrank F (radical C)=2)
    (i:Fin 3) (j:Fin 2):(J.pos (pair2223 i j)).2≠0 :=by
  intro e
  have r:J.pos (pair2223 i j)=0:=Prod.ext (J.pos_external ev hr i j) e
  exact H.mark_nz hf hr _ (J.E.symm.map_eq_zero_iff.mp r)

theorem secant_shift (hr:Module.finrank F (radical C)=2) (i:Fin 3) (j:Fin 2):
    (J.pos (pair2223 i j)).2+J.g=(J.pos (pair2223 i (1-j))).2:=by
  fin_cases j
  all_goals rw [←J.external_sum hr i]
  · change (J.pos (pair2223 i 0)).2+((J.pos (pair2223 i 0)).2+(J.pos (pair2223 i 1)).2)=
        (J.pos (pair2223 i 1)).2
    exact (by decide : ∀ a b:Word 4,a+(a+b)=b) _ _
  · change (J.pos (pair2223 i 1)).2+((J.pos (pair2223 i 0)).2+(J.pos (pair2223 i 1)).2)=
        (J.pos (pair2223 i 0)).2
    exact (by decide : ∀ a b:Word 4,b+(a+b)=a) _ _

theorem g_nonsing (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅):
    hyp4 J.g=1:=by
  have inj:=J.external_inj ev hi hr
  have gn:J.g≠0:=by
    intro e
    have s:=J.external_sum hr 0
    rw [e] at s
    have h:(J.pos (pair2223 0 0)).2=(J.pos (pair2223 0 1)).2:=
      (by decide : ∀ a b:Word 4,a+b=0→a=b) _ _ s
    have z:((0,0):Fin 3×Fin 2)=(0,1):=inj h
    exact (by decide : ((0,0):Fin 3×Fin 2)≠(0,1)) z
  apply (Binary60.Low.bitCases _).resolve_left
  intro q
  let S:Finset (Word 4):=Finset.univ.image (fun i:Fin 3×Fin 2=>(J.pos (pair2223 i.1 i.2)).2)
  have sc:S.card=6:=by rw [Finset.card_image_of_injective _ inj,Finset.card_univ]; decide
  have incl:S⊆endpoints J.g:=by
    intro x hx
    obtain ⟨⟨i,j⟩,_,rfl⟩:=Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,J.external_ne ev hf hr i j,fun r=>?_,
      J.external_quad hk ev br hr empty i j,?_⟩
    · have s:=J.secant_shift hr i j
      rw [r,(by decide : ∀ x:Word 4,x+x=0)] at s
      exact J.external_ne ev hf hr i _ s.symm
    · rw [J.secant_shift hr]
      exact J.external_quad hk ev br hr empty i _
  have c:=Finset.card_le_card incl
  rw [sc,singular_cap J.g gn q] at c
  omega

theorem axes_outer (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (E:Axes≃ₗ[F] Word 4) (form:∀ x,hyp4 (E x)=quad x) (g:E G=J.g):
    (Finset.univ.image (fun i:Fin 3×Fin 2=>E.symm (J.pos (pair2223 i.1 i.2)).2))=outer :=by
  apply Finset.eq_of_subset_of_card_le
  · intro x h
    obtain ⟨⟨i,j⟩,_,rfl⟩:=Finset.mem_image.mp h
    apply outer_law
    · rw [←form,E.apply_symm_apply]
      exact J.external_quad hk ev br hr empty i j
    · rw [←form,map_add,E.apply_symm_apply,g,J.secant_shift hr]
      exact J.external_quad hk ev br hr empty i _
  · have i:Function.Injective (fun j:Fin 3×Fin 2=>E.symm (J.pos (pair2223 j.1 j.2)).2):=
      E.symm.injective.comp (J.external_inj ev hi hr)
    rw [outer_card,Finset.card_image_of_injective _ i,Finset.card_univ]
    decide

end Binary57.NineZero.NineChart.PairsWitt
