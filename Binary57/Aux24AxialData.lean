import Binary57.Aux24Pairing
namespace Binary57.EightEven
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates
open scoped BigOperators Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 2550000

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 8} {L:Submodule F (Word 6)}
  (H:EvenChart24 D T L)

def mu : Plane→ₗ[F] F :=
  (LinearMap.proj (1:Fin 2)).comp (H.mix.comp (LinearMap.inl F Plane Plane))

def nu : Plane→ₗ[F] F :=
  (LinearMap.proj (0:Fin 2)).comp (H.mix.comp (LinearMap.inr F Plane Plane))

theorem axis_values (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (Q:L→F) (q0:Q 0=0) (h:ℕ)
    (lawL:∀ p:L,p.val≠0→(wt (T.eval p.val):ℤ)=
      2*((D.qBase p.val).val:ℤ)+4*(Q p).val+4*D.signedMarks h p.val)
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks h p):
    (∀ x,Q (H.J (x,0))=mu H x) ∧ (∀ y,Q (H.J (0,y))=nu H y) :=by
  have notS (p:XY):(H.J p).val≠D.markSum:=by
    intro e
    rw [←H.atL,←H.sAt] at e
    have r:(0:Plane)=1:=congrArg Prod.snd (H.E.injective e)
    exact (by decide : (0:Plane)≠1) r
  have q1 (x:Plane) (nz:x≠0):anis x=1:=(by decide : ∀ x:Plane,x≠0→anis x=1) x nz
  have claim (p:XY) (nz:p≠0) (q:D.qBase (H.J p).val=1) (v:F)
      (w:wt (T.eval (H.J p).val)=2+4*v.val):Q (H.J p)=v:=by
    have f:=D.aux24_nonsingular_weight hk ev br hi hr empty T L Q h lawL lawO (H.J p).val
      (fun e=>nz (H.J.map_eq_zero_iff.mp (Subtype.ext e))) q
    rw [dif_pos (H.J p).property,if_neg (notS p),add_zero,w,Nat.cast_add,Nat.cast_mul] at f
    change (2+4*(v.val:ℤ))=2+4*((Q (H.J p)).val:ℤ) at f
    apply ZMod.val_injective 2
    omega
  constructor
  · intro x
    by_cases z:x=0
    · rw [z,show ((0:Plane),(0:Plane))=0 from rfl,map_zero,q0,map_zero]
    · refine claim (x,0) (fun h=>z (congrArg Prod.fst h)) ?_ _ ?_
      · rw [←H.atL,H.form,q1 x z,show anis (0:Plane)=0 by decide,add_zero,add_zero]
      · rw [←H.atL,H.evalWeight,if_neg z,if_pos rfl]
        change 2+4*((H.mix (x,0)) 1+0).val=2+4*((H.mix (x,0)) 1).val
        rw [add_zero]
  · intro y
    by_cases z:y=0
    · rw [z,show ((0:Plane),(0:Plane))=0 from rfl,map_zero,q0,map_zero]
    · refine claim (0,y) (fun h=>z (congrArg Prod.snd h)) ?_ _ ?_
      · rw [←H.atL,H.form,q1 y z,show anis (0:Plane)=0 by decide,zero_add,add_zero]
      · rw [←H.atL,H.evalWeight,if_neg z,if_pos rfl]
        change 4*((H.mix (0,y)) 0+0).val+2=2+4*((H.mix (0,y)) 0).val
        rw [add_zero,add_comm]

theorem dual_in_coordinates (Q:L→F) (degree:degreeLE 2 Q) (q0:Q 0=0)
    (gauss:(∑ t:L,sign (Q t))=4∨(∑ t:L,sign (Q t))= -4)
    (ax:(∀ x,Q (H.J (x,0))=mu H x) ∧ (∀ y,Q (H.J (0,y))=nu H y)):
    ∃ P:Plane≃ₗ[F] Plane,∀ x y,Q (H.J (x,y))=dot x (P y)+mu H x+nu H y :=by
  let aux (p:XY):F:=Q (H.J p)
  have d:degreeLE 2 aux:=degree_precomp 2 H.J.toLinearMap.toAddMonoidHom Q degree
  have z:aux 0=0:=by unfold aux; rw [map_zero,q0]
  have e:(∑ p:XY,sign (aux p))=∑ t:L,sign (Q t):=Equiv.sum_comp H.J.toEquiv (fun x:L=>sign (Q x))
  have g:(∑ p:XY,sign (aux p))=4∨(∑ p:XY,sign (aux p))= -4:=by rw [e]; exact gauss
  exact auxiliary_pairing aux d z g (mu H) (nu H) ax.1 ax.2

end Binary57.EightEven
