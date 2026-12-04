import Binary57.ThirteenFivePlane

namespace Binary57.ThirteenFive
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic EightOdd
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def canonicalGamma : Finset (Word 8):={maskP,maskD,bits8 184,bits8 139,bits8 85}

theorem canonical_frame (Γ:Finset (Word 8)) (G:ModelInput.FrameProperties Γ)
    (a:maskP∈Γ) (b:maskD∈Γ)
    (shape:∀ x∈Γ,planeShape x ∧ (wt x=2∨wt x=4)):
    ∃ p:Equiv.Perm (Fin 8),(∀ x:Word 8,planeShape x↔planeShape (Cost.permute p x))∧
      (∀ x:Word 8,fiveSpace x↔fiveSpace (Cost.permute p x)) ∧
      Cost.permute p maskW=maskW ∧ Γ.image (Cost.permute p)=canonicalGamma:=by
  have even:
      ∀ x:Word 8,planeShape x→(wt x=2∨wt x=4)→x 0=0→
      x=maskP∨x=maskD∨x=maskP+maskD∨x=bits8 184∨x=bits8 216:=by decide +kernel
  let E:=Γ.filter (fun x=>x 0=0)
  have card1: (Γ.filter (fun x=>x 0=1)).card=2:=frame_bit_count G 0
  have card0:E.card=3:=by
    have eq:Γ.filter (fun x=>¬x 0=0)=Γ.filter (fun x=>x 0=1):=by
      ext x
      simp only [Finset.mem_filter]
      exact and_congr_right (fun _=>(by decide : ∀ b:F,b≠0↔b=1) _)
    have e:=Finset.card_filter_add_card_filter_not (s:=Γ) (fun x:Word 8=>x 0=0)
    rw [eq,card1,G.size] at e
    change E.card+2=5 at e
    omega
  obtain ⟨y,yE,n⟩:=Finset.exists_mem_notMem_of_card_lt_card
    (show ({maskP,maskD}:Finset (Word 8)).card<E.card by rw [card0]; decide)
  obtain ⟨ym,y0⟩:=Finset.mem_filter.mp yE
  have ym':y=bits8 184∨y=bits8 216:=by
    rcases even y (shape y ym).1 (shape y ym).2 y0 with e|e|e|e|e
    · exact False.elim (n (e ▸ Finset.mem_insert_self _ _))
    · exact False.elim (n (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · exact False.elim (G.avoids _ a _ b (by decide) (e ▸ ym))
    · exact Or.inl e
    · exact Or.inr e
  let P (b:Bool):Equiv.Perm (Fin 8):=if b then Equiv.swap 5 6 else Equiv.refl _
  let R (b:Bool):Equiv.Perm (Fin 8):=if b then Equiv.swap 1 2 else Equiv.refl _
  have law : ∀ w:Bool,∀ u:Bool,
      (∀ x:Word 8,planeShape x↔planeShape (Cost.permute ((R u).trans (P w)) x)) ∧
      (∀ x:Word 8,fiveSpace x↔fiveSpace (Cost.permute ((R u).trans (P w)) x)) ∧
      Cost.permute ((R u).trans (P w)) maskW=maskW:=by decide +kernel
  obtain ⟨p,py⟩:∃ p:Bool,Cost.permute (P p) y=bits8 184:=by
    rcases ym' with ym'|ym'
    · exact ⟨false,by rw [ym']; decide⟩
    · exact ⟨true,by rw [ym']; decide⟩
  let A:=Cost.permute (P p)
  let H:=Γ.image A
  have hp:maskP∈H:=Finset.mem_image.mpr ⟨maskP,a,(by decide : ∀ p:Bool,Cost.permute (P p) maskP=maskP) p⟩
  have hd:maskD∈H:=Finset.mem_image.mpr ⟨maskD,b,(by decide : ∀ p:Bool,Cost.permute (P p) maskD=maskD) p⟩
  have ha:bits8 184∈H:=Finset.mem_image.mpr ⟨y,ym,py⟩
  have GG:ModelInput.FrameProperties H:=G.permute _
  have hshape (x:Word 8) (hx:x∈H):planeShape x∧(wt x=2∨wt x=4):=by
    obtain ⟨z,zm,rfl⟩:=Finset.mem_image.mp hx
    have q : ∀ p:Bool,∀ x:Word 8,planeShape x↔planeShape (Cost.permute (P p) x):=by decide +kernel
    exact ⟨(q p z).mp (shape z zm).1,by rw [show wt (A z)=wt z from permute_weight _ _]; exact (shape z zm).2⟩
  let H0:=H.filter (fun x=>x 0=0)
  have hc:H0.card=3:=by
    have eq:H.filter (fun x=>¬x 0=0)=H.filter (fun x=>x 0=1):=by
      ext x
      simp only [Finset.mem_filter]
      exact and_congr_right (fun _=>(by decide : ∀ b:F,b≠0↔b=1) _)
    have e:=Finset.card_filter_add_card_filter_not (s:=H) (fun x:Word 8=>x 0=0)
    rw [eq,frame_bit_count GG 0,GG.size] at e
    change H0.card+2=5 at e
    omega
  have h0:H0={maskP,maskD,bits8 184}:=by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x e
      simp only [Finset.mem_insert,Finset.mem_singleton] at e
      rcases e with rfl|rfl|rfl
      · exact Finset.mem_filter.mpr ⟨hp,by decide⟩
      · exact Finset.mem_filter.mpr ⟨hd,by decide⟩
      · exact Finset.mem_filter.mpr ⟨ha,by decide⟩
    · rw [hc]; decide
  let H7:=H.filter (fun x=>x 7=1)
  have h7:H7.card=2:=frame_bit_count GG 7
  obtain ⟨w,w7,wn⟩:=Finset.exists_mem_notMem_of_card_lt_card
    (show ({bits8 184}:Finset (Word 8)).card<H7.card by rw [h7,Finset.card_singleton]; decide)
  obtain ⟨wm,wv⟩:=Finset.mem_filter.mp w7
  have wo:w 0=1:=by
    apply (Binary60.Low.bitCases (w 0)).resolve_left
    intro e
    have q:w∈H0:=Finset.mem_filter.mpr ⟨wm,e⟩
    rw [h0] at q
    simp only [Finset.mem_insert,Finset.mem_singleton] at q
    rcases q with rfl|rfl|rfl
    · exact (by decide : maskP 7≠1) wv
    · exact (by decide : maskD 7≠1) wv
    · exact wn (Finset.mem_singleton_self _)
  have choices:∀ w:Word 8,planeShape w→(wt w=2∨wt w=4)→w 0=1→w 7=1→
    w=bits8 139∨w=bits8 141:=by decide +kernel
  obtain ⟨r,rw0⟩:∃ r:Bool,Cost.permute (R r) w=bits8 139:=by
    rcases choices w (hshape w wm).1 (hshape w wm).2 wo wv with e|e
    · exact ⟨false,by rw [e]; decide⟩
    · exact ⟨true,by rw [e]; decide⟩
  let B:=Cost.permute (R r)
  have fixed : ∀ r:Bool,Cost.permute (R r) maskP=maskP ∧ Cost.permute (R r) maskD=maskD ∧
      Cost.permute (R r) (bits8 184)=bits8 184:=by decide +kernel
  let S:Finset (Word 8):={maskP,maskD,bits8 184,bits8 139}
  have sub:S⊆H.image B:=by
    intro x e
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at e
    rcases e with rfl|rfl|rfl|rfl
    · exact Finset.mem_image.mpr ⟨_,hp,(fixed r).1⟩
    · exact Finset.mem_image.mpr ⟨_,hd,(fixed r).2.1⟩
    · exact Finset.mem_image.mpr ⟨_,ha,(fixed r).2.2⟩
    · exact Finset.mem_image.mpr ⟨_,wm,rw0⟩
  refine ⟨(R r).trans (P p),(law p r).1,(law p r).2.1,(law p r).2.2,?_⟩
  have h:=complete_frame _ S (GG.permute _) sub (by decide)
  rw [show insert (∑ x∈S,x) S=canonicalGamma by decide,Finset.image_image] at h
  exact h

end Binary57.ThirteenFive
