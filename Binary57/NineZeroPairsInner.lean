import Binary57.NineZeroPairsTest
import Mathlib.Algebra.CharP.Pi
namespace Binary57.NineZero.NineChart.PairsWitt
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates PairsAxes
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2100000

private theorem three_axes (x y z:Axes) (qx:quad x=1) (qy:quad y=1) (qz:quad z=1)
    (sum:x+y+z=PairsAxes.G):x=y ∨ x=z ∨ y=z :=by
  have xp:=congrArg Prod.fst sum
  have yp:=congrArg Prod.snd sum
  change x.1+y.1+z.1=PairsAxes.A at xp
  change x.2+y.2+z.2=0 at yp
  have no : ∀ a b c:Plane,a≠0→b≠0→c≠0→a+b+c=PairsAxes.A→a=b∨a=c∨b=c:=by decide +kernel
  rcases axis_nonsing x qx with ⟨ax,bx⟩|⟨ax,bx⟩ <;>
    rcases axis_nonsing y qy with ⟨ay,by'⟩|⟨ay,by'⟩ <;>
    rcases axis_nonsing z qz with ⟨az,bz⟩|⟨az,bz⟩
  · rcases no _ _ _ ax ay az xp with e|e|e
    · exact Or.inl (Prod.ext e (bx.trans by'.symm))
    · exact Or.inr (Or.inl (Prod.ext e (bx.trans bz.symm)))
    · exact Or.inr (Or.inr (Prod.ext e (by'.trans bz.symm)))
  · exact (bz (by simpa only [bx,by',zero_add] using yp)).elim
  · exact (by' (by simpa only [bx,bz,zero_add,add_zero] using yp)).elim
  · have eq:y.2=z.2:=(add_eq_zero_iff_eq _ _).mp (by simpa only [bx,zero_add] using yp)
    exact Or.inr (Or.inr (Prod.ext (ay.trans az.symm) eq))
  · exact (bx (by simpa only [by',bz,add_zero] using yp)).elim
  · have eq:x.2=z.2:=(add_eq_zero_iff_eq _ _).mp (by simpa only [by',add_zero] using yp)
    exact Or.inr (Or.inl (Prod.ext (ax.trans az.symm) eq))
  · have eq:x.2=y.2:=(add_eq_zero_iff_eq _ _).mp (by simpa only [bz,add_zero] using yp)
    exact Or.inl (Prod.ext (ax.trans ay.symm) eq)
  · exact (show PairsAxes.A≠0 by decide) (by simpa only [ax,ay,az,zero_add] using xp.symm) |>.elim

variable {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9}
  {H:NineChart D m} {large:H.kind=3} (J:H.PairsWitt large)

theorem u_projection_inj (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2):
    Function.Injective (fun i:Fin 3=>(J.pos (right3 i)).1) :=by
  intro i j e
  have r:∀ p:Plane,tripleLinear right3 p (right3 i)=tripleLinear right3 p (right3 j):=by
    intro p
    have hi:=J.pos_pair ev (right3 i) p 0
    have hj:=J.pos_pair ev (right3 j) p 0
    have z:∀ w:Word 4,wPair w 0=0:=by decide
    rw [J.axis,z,add_zero] at hi hj
    have f (i:Fin 3):D.quotientPair (H.mark (right3 i)) (H.E.symm (H.triple2223 large p))=
        tripleLinear right3 p (right3 i):=H.point_eval hr (right3 i) (H.triple2223 large p)
    change (J.pos (right3 i)).1=(J.pos (right3 j)).1 at e
    rw [f,e] at hi
    rw [f] at hj
    exact hi.trans hj.symm
  exact (by decide +kernel : ∀ i j:Fin 3,
    (∀ p:Plane,tripleLinear right3 p (right3 i)=tripleLinear right3 p (right3 j))→i=j) i j r

theorem internal_repeated (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (E:Axes≃ₗ[F] Word 4) (form:∀ x,hyp4 (E x)=quad x) (g:E PairsAxes.G=J.g):
    ∃ p:Equiv.Perm (Fin 3),∃ w:Plane,(w=PairsAxes.B∨w=PairsAxes.A+PairsAxes.B) ∧
      J.intCoord E (p 0)=(w,0) ∧ J.intCoord E (p 1)=(w,0) ∧ J.intCoord E (p 2)=PairsAxes.G :=by
  let Y:=J.intCoord E
  have q (i:Fin 3):quad (Y i)=1:=by
    rw [←form]
    change hyp4 (E (E.symm (J.pos (right3 i)).2))=1
    rw [E.apply_symm_apply]
    exact J.internal_quad hk ev br hr empty i
  have add:Y 0+Y 1+Y 2=PairsAxes.G:=by
    apply E.injective
    change E (E.symm (J.pos (right3 0)).2+E.symm (J.pos (right3 1)).2+E.symm (J.pos (right3 2)).2)=E PairsAxes.G
    rw [map_add,map_add,E.apply_symm_apply,E.apply_symm_apply,E.apply_symm_apply,g,J.internal_sum hr]
  obtain ⟨p,rep⟩:∃ p:Equiv.Perm (Fin 3),Y (p 0)=Y (p 1) :=by
    rcases three_axes _ _ _ (q 0) (q 1) (q 2) add with z|z|z
    · exact ⟨Equiv.refl _,z⟩
    · exact ⟨Equiv.swap 1 2,z⟩
    · exact ⟨Equiv.swap 0 2,z.symm⟩
  have eq0:Y (p 2)=PairsAxes.G:=by
    have h:=Equiv.sum_comp p Y
    rw [Fin.sum_univ_three,Fin.sum_univ_three] at h
    change Y (p 0)+Y (p 1)+Y (p 2)=Y 0+Y 1+Y 2 at h
    rw [←rep,CharTwo.add_self_eq_zero,zero_add,add] at h
    exact h
  have nz (d:Plane) (dn:d≠0):axisPair (Y (p 0)) (PairsAxes.A,d)=1:=by
    obtain ⟨u,un,ou⟩:=J.ext_test hk hd ev hi br hr empty E form g d dn
    apply (Binary60.Low.bitCases _).resolve_left
    intro h
    have s0:symplectic (J.pos (right3 (p 0))).1 u=0:=(ou _).trans h
    have s1:symplectic (J.pos (right3 (p 1))).1 u=0:=(ou _).trans (by change axisPair (Y (p 1)) (PairsAxes.A,d)=0; rw [←rep]; exact h)
    have inj:=J.u_projection_inj ev hr
    have ne:(J.pos (right3 (p 0))).1≠(J.pos (right3 (p 1))).1:=fun t=>
      (by decide : (0:Fin 3)≠1) (p.injective (inj t))
    have v : ∀ a u:Plane,a≠0→u≠0→ symplectic a u=0→a=u:=by decide +kernel
    exact ne ((v _ _ (J.pos_internal ev hr _) un s0).trans
      (v _ _ (J.pos_internal ev hr _) un s1).symm)
  have test : ∀ x:Axes,quad x=1→(∀ d:Plane,d≠0→axisPair x (PairsAxes.A,d)=1)→
      x=(PairsAxes.B,0)∨x=(PairsAxes.A+PairsAxes.B,0):=by decide +kernel
  have finish (w:Plane) (h:w=PairsAxes.B∨w=PairsAxes.A+PairsAxes.B) (e:Y (p 0)=(w,0)):=
    (show ∃ perm:Equiv.Perm (Fin 3),∃ w:Plane,(w=PairsAxes.B∨w=PairsAxes.A+PairsAxes.B) ∧
      J.intCoord E (perm 0)=(w,0) ∧ J.intCoord E (perm 1)=(w,0) ∧ J.intCoord E (perm 2)=PairsAxes.G
      from ⟨p,w,h,e,rep.symm.trans e,eq0⟩)
  rcases test _ (q _) nz with t|t
  · exact finish PairsAxes.B (Or.inl rfl) t
  · exact finish (PairsAxes.A+PairsAxes.B) (Or.inr rfl) t

end Binary57.NineZero.NineChart.PairsWitt
