import Binary57.NineZeroTwoTriplesWitt
namespace Binary57.NineZero.NineChart.TwoTriplesCoordinates
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2350000

variable {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9} {H:NineChart D m}
  {small:H.kind=0 ∨ H.kind=1} {G:H.TripleAligned small} (J:TwoTriplesCoordinates G)

noncomputable def position (i:Fin 9):Space:=J.E.symm (H.mark i)

theorem pos_law (i:Fin 9):D.qBase (H.mark i)=WittCoordinates.form (J.position i):=by
  have e:=J.form (J.position i)
  rwa [position,J.E.apply_symm_apply] at e

theorem pos_inj (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2):
    Function.Injective J.position:=J.E.symm.injective.comp (H.mark_injective hi hr)

theorem pos_mark_plane (i:Fin 3) : ∃ k≠0,J.position (bottom3 i)=((k,0),0):=by
  obtain ⟨k,kn,h⟩:=G.kiri i
  exact ⟨k,kn,J.E.injective (by rw [J.markPlane,position,J.E.apply_symm_apply,h]) |>.symm⟩

theorem point_coord_pair (ev:∀ x:C,2∣wt x.val) (i:Fin 9) (r:Space):
    D.quotientPair (H.mark i) (J.E r)=
      dot (J.position i).1.1 r.1.2+dot r.1.1 (J.position i).1.2+
      symplectic (J.position i).2 r.2 :=by
  have z:=polar_witt ev J.E J.form (J.position i) r
  rwa [position,J.E.apply_symm_apply] at z

private theorem row_symplectic (a b:Plane):symplectic a b=dot b (row a):=
  (symplectic_dot a b).trans (dot_comm _ _)

private theorem dot_dual0 : ∀ l:Plane,(∀ w:Plane,dot w l=0)→l=0:=by decide
private theorem symplectic_dual0 : ∀ l:Plane,(∀ w:Plane,symplectic l w=0)→l=0:=by decide
private theorem row_invol : ∀ w:Plane,row (row w)=w:=by decide

theorem left_position (ev:∀ x:C,2∣wt x.val)
    (hr:Module.finrank F (radical C)=2) (i:Fin 3) :
    (J.position (left3 i)).1.2=row (J.position (left3 i)).2 :=by
  obtain ⟨A,r⟩:=G.right
  let a:=J.position (left3 i)
  have t (w:Plane): dot w a.1.2+symplectic a.2 w=0:=by
    have q:=J.point_coord_pair ev (left3 i) ((w,0),w)
    rw [J.rightPlane,r] at q
    have h:D.quotientPair (H.mark (left3 i)) (H.rightPair small (A w))=0:=
      H.triple_orthogonal hr right3 _ _ (fun j=>
        (by decide : ∀ i j:Fin 3,left3 i≠right3 j) i j) (A w)
    rw [h] at q
    simpa [a,dot] using q.symm
  have z:∀ w:Plane,dot w (a.1.2+row a.2)=0:=by
    intro w
    rw [dot_add_right,←row_symplectic]
    exact t w
  exact (add_eq_zero_iff_eq _ _).mp (dot_dual0 _ z)

theorem right_position (ev:∀ x:C,2∣wt x.val)
    (hr:Module.finrank F (radical C)=2) (i:Fin 3) :
    (J.position (right3 i)).2=0:=by
  obtain ⟨A,r⟩:=G.left
  apply symplectic_dual0
  intro w
  have q:=J.point_coord_pair ev (right3 i) ((0,0),w)
  rw [J.leftPlane,r] at q
  have h:D.quotientPair (H.mark (right3 i)) (H.leftPair small (A w))=0:=
    H.triple_orthogonal hr left3 _ _ (fun j=>
      (by decide : ∀ i j:Fin 3,right3 i≠left3 j) i j) (A w)
  rw [h] at q
  simpa [dot] using q.symm

def axis (right:Bool) : Fin 3→Fin 9 :=if right then right3 else left3

private theorem triple_eval_inj (side:Bool) :
    Function.Injective (fun i:Fin 3=>fun w:Plane=>tripleLinear (axis side) w (axis side i)):=
  (by decide +kernel : ∀ side:Bool,Function.Injective (fun i:Fin 3=>fun w:Plane=>
    tripleLinear (axis side) w (axis side i))) side

private theorem triple_eval_ne (side:Bool) (i:Fin 3):
    ∃ w:Plane,tripleLinear (axis side) w (axis side i)≠0 :=
  (by decide +kernel : ∀ side:Bool,∀ i:Fin 3,∃ w:Plane,
    tripleLinear (axis side) w (axis side i)≠0) side i

def jpoint (x:Space):Plane:=row x.1.2

theorem zero_jpoint_cases (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (side:Bool) (i:Fin 3) :
    jpoint (J.position (axis side i))≠0 :=by
  intro e
  have l:(J.position (axis side i)).1.2=0:=by
    rw [←row_invol (J.position (axis side i)).1.2]
    change row (jpoint (J.position (axis side i)))=0
    rw [e]; decide
  obtain ⟨w,nz⟩:=triple_eval_ne side i
  cases side
  · obtain ⟨A,r⟩:=G.left
    obtain ⟨v,hv⟩:=A.surjective w
    have q:=J.point_coord_pair ev (left3 i) ((0,0),v)
    rw [J.leftPlane,r,hv] at q
    have ww:(J.position (left3 i)).2=0:=by
      have le:=J.left_position ev hr i
      rw [show (J.position (left3 i)).1.2=0 from l] at le
      rw [←row_invol (J.position (left3 i)).2,←le]
      decide
    rw [ww] at q
    have qe:D.quotientPair (H.mark (left3 i)) (H.leftPair small w)=
        tripleLinear left3 w (left3 i):=H.point_eval hr (left3 i) (H.tLeft small w)
    exact nz (qe.symm.trans (q.trans (by simp [dot,symplectic])))
  · obtain ⟨A,r⟩:=G.right
    obtain ⟨v,hv⟩:=A.surjective w
    have q:=J.point_coord_pair ev (right3 i) ((v,0),v)
    rw [J.rightPlane,r,hv] at q
    rw [J.right_position ev hr i,show (J.position (right3 i)).1.2=0 from l] at q
    have qe:D.quotientPair (H.mark (right3 i)) (H.rightPair small w)=
        tripleLinear right3 w (right3 i):=H.point_eval hr (right3 i) (H.tRight small w)
    exact nz (qe.symm.trans (q.trans (by simp [dot,symplectic])))

theorem jpoint_injective (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2) (side:Bool):
    Function.Injective (fun i=>jpoint (J.position (axis side i))) :=by
  intro i j h
  have l:(J.position (axis side i)).1.2=(J.position (axis side j)).1.2:=by
    simpa only [jpoint,row_invol] using congrArg row h
  apply triple_eval_inj side
  funext w
  cases side
  · obtain ⟨A,r⟩:=G.left
    obtain ⟨v,hv⟩:=A.surjective w
    have t (k:Fin 3):tripleLinear left3 w (left3 k)=symplectic (J.position (left3 k)).2 v:=by
      have q:=J.point_coord_pair ev (left3 k) ((0,0),v)
      rw [J.leftPlane,r,hv] at q
      have eq:D.quotientPair (H.mark (left3 k)) (H.leftPair small w)=
          tripleLinear left3 w (left3 k):=H.point_eval hr (left3 k) (H.tLeft small w)
      rw [eq] at q
      simpa [dot] using q
    have w':(J.position (left3 i)).2=(J.position (left3 j)).2:=by
      rw [←row_invol (J.position (left3 i)).2,←row_invol (J.position (left3 j)).2,
        ←J.left_position ev hr i,←J.left_position ev hr j]
      exact congrArg row l
    change tripleLinear left3 w (left3 i)=tripleLinear left3 w (left3 j)
    rw [t,t,w']
  · obtain ⟨A,r⟩:=G.right
    obtain ⟨v,hv⟩:=A.surjective w
    have t (k:Fin 3):tripleLinear right3 w (right3 k)=dot v (J.position (right3 k)).1.2:=by
      have q:=J.point_coord_pair ev (right3 k) ((v,0),v)
      rw [J.rightPlane,r,hv,J.right_position ev hr k] at q
      have qe:D.quotientPair (H.mark (right3 k)) (H.rightPair small w)=
          tripleLinear right3 w (right3 k):=H.point_eval hr (right3 k) (H.tRight small w)
      rw [qe] at q
      simpa [dot,symplectic] using q
    change tripleLinear right3 w (right3 i)=tripleLinear right3 w (right3 j)
    rw [t,t,show (J.position (right3 i)).1.2=(J.position (right3 j)).1.2 from l]

theorem jpoint_surjective (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (side:Bool) (p:Plane) (nz:p≠0):∃ i:Fin 3,jpoint (J.position (axis side i))=p:=by
  let S:Finset Plane:=Finset.univ.image (fun i:Fin 3=>jpoint (J.position (axis side i)))
  have c:S.card=3:=by
    rw [Finset.card_image_of_injective _ (J.jpoint_injective ev hr side),Finset.card_univ,Fintype.card_fin]
  have incl:S⊆Finset.univ.erase 0:=by
    intro x hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_erase.mpr ⟨J.zero_jpoint_cases ev hr side i,Finset.mem_univ _⟩
  have eq:S=Finset.univ.erase 0:=Finset.eq_of_subset_of_card_le incl (by rw [c]; decide)
  have mem:p∈S:=eq.symm ▸ Finset.mem_erase.mpr ⟨nz,Finset.mem_univ _⟩
  obtain ⟨i,_,e⟩:=Finset.mem_image.mp mem
  exact ⟨i,e⟩

end Binary57.NineZero.NineChart.TwoTriplesCoordinates
