import Binary57.NineZeroTripleGeometry
namespace Binary57.NineZero.NineChart
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2350000

variable {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9} (H:NineChart D m)

noncomputable def leftPair (small:H.kind=0 ∨ H.kind=1) : Plane→ₗ[F] Word 6 :=
  H.E.symm.toLinearMap.comp (H.tLeft small)

noncomputable def rightPair (small:H.kind=0 ∨ H.kind=1) : Plane→ₗ[F] Word 6 :=
  H.E.symm.toLinearMap.comp (H.tRight small)

noncomputable def mark (i:Fin 9):Word 6 := H.E.symm (H.point i)

theorem mark_injective (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2):
    Function.Injective H.mark:=H.E.symm.injective.comp (H.point_injective hi hr)

theorem mark_nz (hf:full C) (hr:Module.finrank F (radical C)=2) (i:Fin 9):
    H.mark i≠0:=H.E.symm.map_ne_zero_iff.mpr (H.point_nonzero hf hr i)

theorem bottom_mark_sums (hr:Module.finrank F (radical C)=2) (small:H.kind=0 ∨ H.kind=1):
    H.mark (bottom3 0)+H.mark (bottom3 1)+H.mark (bottom3 2)=0:=by
  simpa only [map_add,map_zero,mark] using congrArg H.E.symm (H.bottom_triple_sum hr small)

private theorem char_add_zero (x y:Word 6) (s:x+y=0):x=y:=add_eq_zero_iff_eq _ _ |>.mp s

theorem bottom_orthogonal (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (small:H.kind=0 ∨ H.kind=1) :
    D.quotientPair (H.mark (bottom3 0)) (H.mark (bottom3 1))=0 :=by
  have s:=H.bottom_mark_sums hr small
  have eq:=char_add_zero _ _ s
  have f:=D.base_add_symm ev (H.mark (bottom3 0)) (H.mark (bottom3 1))
  have q (i:Fin 9):D.qBase (H.mark i)=0:=H.point_singular hk ev br hr empty i
  rw [eq,q (bottom3 2),q (bottom3 0),q (bottom3 1),zero_add,zero_add] at f
  exact f.symm

theorem bottom_left_disjoint : ∀ a b:Fin 3,bottom3 a≠left3 b:=by decide
theorem bottom_right_disjoint : ∀ a b:Fin 3,bottom3 a≠right3 b:=by decide

theorem bottom_left_pair (hr:Module.finrank F (radical C)=2)
    (small:H.kind=0 ∨ H.kind=1) (a:Fin 3) (u:Plane):
    D.quotientPair (H.mark (bottom3 a)) (H.leftPair small u)=0:=
  H.triple_orthogonal hr left3 _ (bottom3 a) (bottom_left_disjoint a) u

theorem bottom_right_pair (hr:Module.finrank F (radical C)=2)
    (small:H.kind=0 ∨ H.kind=1) (a:Fin 3) (u:Plane):
    D.quotientPair (H.mark (bottom3 a)) (H.rightPair small u)=0:=
  H.triple_orthogonal hr right3 _ (bottom3 a) (bottom_right_disjoint a) u

theorem left_anis (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (small:H.kind=0 ∨ H.kind=1) (u:Plane):
    D.qBase (H.leftPair small u)=anis u:=
  H.triple_form left3 (by decide) _ hk hd ev br u

theorem right_anis (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (small:H.kind=0 ∨ H.kind=1) (u:Plane):
    D.qBase (H.rightPair small u)=anis u:=
  H.triple_form right3 (by decide) _ hk hd ev br u

theorem triple_disjoint (small:H.kind=0 ∨ H.kind=1) (u v:Plane)
    (e:H.leftPair small u=H.rightPair small v):u=0 ∧ v=0:=by
  have h:=congrArg Subtype.val (H.E.symm.injective e)
  change tripleLinear left3 u=tripleLinear right3 v at h
  exact (by decide +kernel : ∀ u v:Plane,
    tripleLinear left3 u=tripleLinear right3 v→u=0 ∧ v=0) u v h

theorem polar_witt (ev:∀ x:C,2∣wt x.val) (E:Space≃ₗ[F] Word 6)
    (q:∀ u,D.qBase (E u)=WittCoordinates.form u) (x y:Space):
    D.quotientPair (E x) (E y)=dot x.1.1 y.1.2+dot y.1.1 x.1.2+symplectic x.2 y.2 :=by
  have e:=D.base_add_symm ev (E x) (E y)
  rw [←map_add,q,q,q] at e
  have l (x y:Space):WittCoordinates.form (x+y)=WittCoordinates.form x+WittCoordinates.form y+
     (dot x.1.1 y.1.2+dot y.1.1 x.1.2+symplectic x.2 y.2):=by
    unfold WittCoordinates.form
    simp only [Prod.fst_add,Prod.snd_add,dot_add_left,dot_add_right,anis_add]
    abel
  rw [l] at e
  exact (add_left_cancel e).symm

structure TripleWitt (H:NineChart D m) (small:H.kind=0 ∨ H.kind=1) where
  E:Space≃ₗ[F] Word 6
  law:∀ u,D.qBase (E u)=WittCoordinates.form u
  low:∀ k,E ((k,0),0)=pairSpan (H.mark (bottom3 0)) (H.mark (bottom3 1)) k
  left_l:∀ x,(E.symm (H.leftPair small x)).1.2=0
  right_l:∀ x,(E.symm (H.rightPair small x)).1.2=0

theorem triple_witt (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (small:H.kind=0 ∨ H.kind=1):Nonempty (H.TripleWitt small) :=by
  let a:=H.mark (bottom3 0)
  let b:=H.mark (bottom3 1)
  have an:a≠0:=H.mark_nz hf hr _
  have bn:b≠0:=H.mark_nz hf hr _
  have ab:a≠b:=fun e=>(by decide : bottom3 0≠bottom3 1) (H.mark_injective hi hr e)
  have aq:D.qBase a=0:=H.point_singular hk ev br hr empty _
  have bq:D.qBase b=0:=H.point_singular hk ev br hr empty _
  obtain ⟨E,low,law⟩:=D.prescribed_witt hk ev br hr a b an bn ab aq bq (H.bottom_orthogonal hk ev br hr empty small)
  have q (x:Space):D.qBase (E x)=WittCoordinates.form x:=by
    obtain ⟨⟨k,l⟩,w⟩:=x
    exact law k l w
  have aE:E ((unit 2 0,0),0)=a:=by rw [low]; simp [pairSpan,unit,Pi.single_apply]
  have bE:E ((unit 2 1,0),0)=b:=by rw [low]; simp [pairSpan,unit,Pi.single_apply]
  have plane (x:Word 6) (p:D.quotientPair a x=0) (r:D.quotientPair b x=0):
      (E.symm x).1.2=0:=by
    let X:=E.symm x
    have eq:E X=x:=E.apply_symm_apply x
    have t0:=polar_witt ev E q ((unit 2 0,0),0) X
    have t1:=polar_witt ev E q ((unit 2 1,0),0) X
    rw [aE,eq,p] at t0
    rw [bE,eq,r] at t1
    have low0:∀ y:Space,dot (unit 2 0) y.1.2+dot y.1.1 0+symplectic 0 y.2=y.1.2 0:=by decide +kernel
    have low1:∀ y:Space,dot (unit 2 1) y.1.2+dot y.1.1 0+symplectic 0 y.2=y.1.2 1:=by decide +kernel
    have u:=t0.trans (low0 X)
    have v:=t1.trans (low1 X)
    funext i
    fin_cases i
    · exact u.symm
    · exact v.symm
  exact ⟨⟨E,q,low,fun x=>plane _ (H.bottom_left_pair hr small 0 x) (H.bottom_left_pair hr small 1 x),
    fun x=>plane _ (H.bottom_right_pair hr small 0 x) (H.bottom_right_pair hr small 1 x)⟩⟩

end Binary57.NineZero.NineChart
