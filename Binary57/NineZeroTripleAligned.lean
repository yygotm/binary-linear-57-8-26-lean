import Binary57.NineZeroWittBasis
import Binary57.SixAuxAxesNormal
namespace Binary57.NineZero.NineChart
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates Symplectic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9} {H:NineChart D m}
  {small:H.kind=0 ∨ H.kind=1} (W:H.TripleWitt small)

private def firstK : Space→ₗ[F] Plane :=
  (LinearMap.fst F Plane Plane).comp (LinearMap.fst F (Plane×Plane) Plane)
private theorem dot_plane_zero : ∀ k:Plane,dot k 0=0:=by decide
private def lastW : Space→ₗ[F] Plane := LinearMap.snd F (Plane×Plane) Plane

structure TripleAligned (H:NineChart D m) (small:H.kind=0 ∨ H.kind=1) where
  K : Plane→ₗ[F] Word 6
  U : Plane→ₗ[F] Word 6
  kinj:Function.Injective K
  uq:∀ w,D.qBase (U w)=anis w
  kq:∀ k,D.qBase (K k)=0
  perp:∀ k w,D.quotientPair (K k) (U w)=0
  kiri:∀ i:Fin 3,∃ k≠0,K k=H.mark (bottom3 i)
  left:∃ A:Plane≃ₗ[F] Plane,∀ w,U w=H.leftPair small (A w)
  right:∃ A:Plane≃ₗ[F] Plane,∀ w,U w+K w=H.rightPair small (A w)
  sumAt:H.mark (bottom3 0)=K (unit 2 0)

include W in
theorem triple_aligned (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2):
    Nonempty (H.TripleAligned small) :=by
  let L:Plane→ₗ[F] Space:=W.E.symm.toLinearMap.comp (H.leftPair small)
  let R:Plane→ₗ[F] Space:=W.E.symm.toLinearMap.comp (H.rightPair small)
  let l:=lastW.comp L
  let r:=lastW.comp R
  have L0 (x:Plane):(L x).1.2=0:=W.left_l x
  have R0 (x:Plane):(R x).1.2=0:=W.right_l x
  have ql (x:Plane):anis (l x)=anis x:=by
    have e:=W.law (L x)
    change D.qBase (W.E (W.E.symm (H.leftPair small x)))=WittCoordinates.form (L x) at e
    rw [W.E.apply_symm_apply,H.left_anis hk hd ev br] at e
    change anis ((L x).2)=anis x
    simpa only [WittCoordinates.form,L0,dot_plane_zero,zero_add] using e.symm
  have qr (x:Plane):anis (r x)=anis x:=by
    have e:=W.law (R x)
    change D.qBase (W.E (W.E.symm (H.rightPair small x)))=WittCoordinates.form (R x) at e
    rw [W.E.apply_symm_apply,H.right_anis hk hd ev br] at e
    change anis ((R x).2)=anis x
    simpa only [WittCoordinates.form,R0,dot_plane_zero,zero_add] using e.symm
  have anis0:∀ u:Plane,anis u=0→u=0:=by decide
  have li:Function.Injective l:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u z
    apply anis0
    rw [←ql,z]
    decide
  have ri:Function.Injective r:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u z
    apply anis0
    rw [←qr,z]
    decide
  let LP:=LinearEquiv.ofBijective l ⟨li,Finite.surjective_of_injective li⟩
  let RP:=LinearEquiv.ofBijective r ⟨ri,Finite.surjective_of_injective ri⟩
  let S:=L.comp LP.symm.toLinearMap
  let T:=R.comp RP.symm.toLinearMap
  let A:=firstK.comp (S+T)
  have atS (w:Plane):S w=((firstK (S w),0),w):=by
    refine Prod.ext (Prod.ext rfl (L0 _)) ?_
    exact LP.apply_symm_apply w
  have atT (w:Plane):T w=((firstK (T w),0),w):=by
    refine Prod.ext (Prod.ext rfl (R0 _)) ?_
    exact RP.apply_symm_apply w
  have addST (w:Plane):S w+T w=((A w,0),0):=by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · change (S w).1.2+(T w).1.2=0
        rw [show (S w).1.2=0 from L0 _,show (T w).1.2=0 from R0 _,add_zero]
    · have a:=congrArg Prod.snd (atS w)
      have b:=congrArg Prod.snd (atT w)
      change (S w).2+(T w).2=0
      rw [a,b]
      funext i; exact CharTwo.add_self_eq_zero _
  have ai:Function.Injective A:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w h
    have q:=addST w
    rw [h] at q
    have q0:S w+T w=0:=q
    have st:S w=T w:=by
      apply Prod.ext
      · apply Prod.ext
        · exact (add_eq_zero_iff_eq _ _).mp (congrArg (fun x:Space=>x.1.1) q0)
        · exact (add_eq_zero_iff_eq _ _).mp (congrArg (fun x:Space=>x.1.2) q0)
      · exact (add_eq_zero_iff_eq _ _).mp (congrArg Prod.snd q0)
    have e:=congrArg W.E st
    change W.E (W.E.symm (H.leftPair small (LP.symm w)))=
      W.E (W.E.symm (H.rightPair small (RP.symm w))) at e
    rw [W.E.apply_symm_apply,W.E.apply_symm_apply] at e
    have z:LP.symm w=0:=(H.triple_disjoint small _ _ e).1
    exact LP.symm.map_eq_zero_iff.mp z
  let A0:=LinearEquiv.ofBijective A ⟨ai,Finite.surjective_of_injective ai⟩
  have nz:A0.symm (unit 2 0)≠0:=A0.symm.map_ne_zero_iff.mpr (by decide)
  obtain ⟨J,j⟩:=SixGrid28.plane_extend _ nz
  let Jk:=J.trans A0
  let K0:Plane→ₗ[F] Space:=LinearMap.inl F (Plane×Plane) Plane |>.comp (LinearMap.inl F Plane Plane)
  let K:=W.E.toLinearMap.comp (K0.comp Jk.toLinearMap)
  let U:=W.E.toLinearMap.comp (S.comp J.toLinearMap)
  have k (x:Plane):K x=W.E ((Jk x,0),0):=rfl
  have u (x:Plane):U x=W.E (S (J x)):=rfl
  have aq (x:Plane):D.qBase (K x)=0:=by rw [k,W.law]; simp [WittCoordinates.form,dot,anis]
  have uq (x:Plane):D.qBase (U x)=anis x:=by
    rw [u,W.law,atS]
    simp only [WittCoordinates.form,dot_plane_zero,zero_add,anis_equiv]
  have KI:Function.Injective K:=fun x y q=>Jk.injective (congrArg (fun p:Space=>p.1.1) (W.E.injective q))
  have orbit (i:Fin 3):∃ k'≠0,K k'=H.mark (bottom3 i):=by
    have a:∀ i:Fin 3,∃ h:Plane,h≠0 ∧ pairSpan (H.mark (bottom3 0)) (H.mark (bottom3 1)) h=
        H.mark (bottom3 i):=by
      intro i
      fin_cases i
      · exact ⟨unit 2 0,by decide,by simp [pairSpan,unit]⟩
      · exact ⟨unit 2 1,by decide,by simp [pairSpan,unit]⟩
      · refine ⟨unit 2 0+unit 2 1,by decide,?_⟩
        rw [map_add,show pairSpan (H.mark (bottom3 0)) (H.mark (bottom3 1)) (unit 2 0)=
          H.mark (bottom3 0) by simp [pairSpan,unit],
          show pairSpan (H.mark (bottom3 0)) (H.mark (bottom3 1)) (unit 2 1)=
          H.mark (bottom3 1) by simp [pairSpan,unit]]
        exact (add_eq_zero_iff_eq _ _).mp (H.bottom_mark_sums hr small)
    obtain ⟨w,wn,eq⟩:=a i
    refine ⟨Jk.symm w,Jk.symm.map_ne_zero_iff.mpr wn,?_⟩
    rw [k,Jk.apply_symm_apply,W.low,eq]
  refine ⟨⟨K,U,KI,uq,aq,fun x y=>?_,orbit,⟨J.trans LP.symm,fun x=>?_⟩,
    ⟨J.trans RP.symm,fun x=>?_⟩,?_⟩⟩
  · rw [k,u,polar_witt ev W.E W.law,atS]
    simp [dot,symplectic]
  · change W.E (W.E.symm (H.leftPair small (LP.symm (J x))))=_
    rw [W.E.apply_symm_apply]
    rfl
  · rw [u,k,←map_add,←show S (J x)+T (J x)=((Jk x,0),0) from addST (J x)]
    have q:S (J x)+(S (J x)+T (J x))=T (J x):=by
      rw [←add_assoc]
      have z:S (J x)+S (J x)=0:=by
        apply Prod.ext
        · apply Prod.ext <;> (funext i; exact CharTwo.add_self_eq_zero _)
        · funext i; exact CharTwo.add_self_eq_zero _
      rw [z,zero_add]
    rw [q]
    exact W.E.apply_symm_apply _
  · rw [k,show Jk (unit 2 0)=unit 2 0 by change A0 (J (unit 2 0))=_; rw [j,A0.apply_symm_apply],W.low]
    simp [pairSpan,unit]

end Binary57.NineZero.NineChart
