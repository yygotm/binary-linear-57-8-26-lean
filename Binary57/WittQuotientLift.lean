import Binary57.PrescribedWitt
namespace Binary57.WittCoordinates
open Binary58 BinaryBasics CodeArithmetic Isotropic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

abbrev Plane := Word 2
abbrev Space := (Plane×Plane)×Plane

def form (u:Space):F:=dot u.1.1 u.1.2+anis u.2

def symplectic (x y:Plane):F:=x 0*y 1+x 1*y 0

theorem anis_add (u v:Plane):anis (u+v)=anis u+anis v+symplectic u v:=
  (by decide : ∀ u v:Plane,anis (u+v)=anis u+anis v+symplectic u v) u v

def row (u:Plane):Plane := ![u 1,u 0]

theorem symplectic_dot (x y:Plane):symplectic x y=dot (row x) y:=by
  simp only [dot,Fin.sum_univ_two,row]
  change x 0*y 1+x 1*y 0=x 1*y 0+x 0*y 1
  rw [add_comm]

def dual2 (A:Plane→ₗ[F] Plane):Plane→ₗ[F] Plane :=
  LinearMap.pi (fun i=>Binary60.dotLin (A (unit 2 i)))

theorem dual2_dot (A:Plane→ₗ[F] Plane) (x y:Plane):
    dot (dual2 A x) y=dot x (A y) := by
  have e:y=y 0 • unit 2 0+y 1 • unit 2 1:=(decompose y).symm.trans (by rw [Fin.sum_univ_two])
  conv_rhs => rw [e]
  rw [map_add,map_smul,map_smul,dot_add_right]
  change (∑ i:Fin 2,dot x (A (unit 2 i))*y i)=_
  rw [Fin.sum_univ_two]
  simp only [dot,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul]
  ring

def crossAdjust (A:Plane→ₗ[F] Plane):Plane→ₗ[F] Plane :=
  LinearMap.pi (fun i=>Binary60.dotLin (row (A (unit 2 i))))

theorem cross_dot (A:Plane→ₗ[F] Plane) (x y:Plane):
    dot (crossAdjust A x) y=symplectic x (A y) := by
  have eq:x=(row (row x)):=by funext i; fin_cases i <;> rfl
  have h (i:Fin 2): dot x (row (A (unit 2 i)))= dot (row x) (A (unit 2 i)):=by
    rw [←symplectic_dot, dot_comm x,←symplectic_dot]
    simp [symplectic,add_comm,mul_comm]
  rw [symplectic_dot,←dual2_dot]
  congr 1
  funext i
  exact h i

def squareAdjust (A:Plane→ₗ[F] Plane):Plane→ₗ[F] Plane :=
  (LinearMap.proj (0:Fin 2)).smulRight ![anis (A (unit 2 0)),0]+
  (LinearMap.proj (1:Fin 2)).smulRight
    ![symplectic (A (unit 2 0)) (A (unit 2 1)),anis (A (unit 2 1))]

theorem square_dot (A:Plane→ₗ[F] Plane) (x:Plane):
    dot (squareAdjust A x) x=anis (A x) := by
  have e:x=x 0 • unit 2 0+x 1 • unit 2 1:=(decompose x).symm.trans (by rw [Fin.sum_univ_two])
  conv_rhs => rw [e,map_add,map_smul,map_smul]
  have f : ∀ a b:F,∀ u v:Plane,
      (a*anis u+b*symplectic u v)*a+(b*anis v)*b=anis (a • u+b • v) := by decide
  unfold dot
  rw [Fin.sum_univ_two]
  change (x 0*anis (A (unit 2 0))+x 1*symplectic (A (unit 2 0)) (A (unit 2 1)))*x 0+
      (x 0*0+x 1*anis (A (unit 2 1)))*x 1=_
  rw [mul_zero,zero_add]
  exact f _ _ _ _

theorem dual2_injective (L:Plane≃ₗ[F] Plane):
    Function.Injective (dual2 L.toLinearMap) := by
  intro x y eq
  funext i
  obtain ⟨v,h⟩:=L.surjective (unit 2 i)
  have e:=congrArg (fun z:Plane=>dot z v) eq
  rw [dual2_dot,dual2_dot] at e
  change dot x (L v)=dot y (L v) at e
  rw [h] at e
  simpa [dot,unit,Pi.single_apply,mul_ite] using e

theorem anis_equiv (W:Plane≃ₗ[F] Plane) (w:Plane):anis (W w)=anis w := by
  have e : ∀ w:Plane,anis w=if w=0 then 0 else 1:=by decide
  simp only [e,W.map_eq_zero_iff]

def liftMap (L W:Plane≃ₗ[F] Plane) (Y:Plane→ₗ[F] Plane):Space→ₗ[F] Space where
  toFun u:=((dual2 L.symm.toLinearMap
    (u.1.1+crossAdjust Y (W u.2)+squareAdjust Y u.1.2),L u.1.2), W u.2+Y u.1.2)
  map_add' u v:=by
    rw [Prod.mk_add_mk]
    apply Prod.ext
    · apply Prod.ext
      · simp only [Prod.fst_add,Prod.snd_add,map_add]
        abel
      · exact map_add L u.1.2 v.1.2
    · simp only [Prod.fst_add,Prod.snd_add,map_add]
      abel
  map_smul' a u:=by
    obtain ⟨⟨k,l⟩,w⟩:=u
    simp only [Prod.smul_mk,RingHom.id_apply,map_smul,smul_add]
    rw [←smul_add,←smul_add,map_smul]

theorem lift_preserves (L W:Plane≃ₗ[F] Plane) (Y:Plane→ₗ[F] Plane) (k l w:Plane):
    form (liftMap L W Y ((k,l),w))=dot k l+anis w := by
  change dot (dual2 L.symm.toLinearMap (k+crossAdjust Y (W w)+squareAdjust Y l)) (L l)+
    anis (W w+Y l)=_
  rw [dual2_dot,LinearEquiv.coe_coe,L.symm_apply_apply,dot_add_left,dot_add_left,
    cross_dot,square_dot,anis_add,anis_equiv]
  have e : ∀ a b c d:F,a+c+d+(b+d+c)=a+b:=by decide
  exact e _ _ _ _

theorem liftMap_injective (L W:Plane≃ₗ[F] Plane) (Y:Plane→ₗ[F] Plane):
    Function.Injective (liftMap L W Y) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro ⟨⟨k,l⟩,w⟩ H
  have hl:l=0:=L.map_eq_zero_iff.mp (congrArg (fun p:Space=>p.1.2) H)
  subst l
  have hw:W w+Y 0=0:=congrArg Prod.snd H
  rw [map_zero,add_zero] at hw
  have hw:=W.map_eq_zero_iff.mp hw
  subst w
  have hl:dual2 L.symm.toLinearMap (k+crossAdjust Y (W 0)+squareAdjust Y 0)=0:=
    congrArg (fun z:Space=>z.1.1) H
  rw [map_zero W,map_zero,map_zero,add_zero,add_zero,←map_zero (dual2 L.symm.toLinearMap)] at hl
  have k0:=dual2_injective L.symm hl
  rw [k0]
  rfl

noncomputable def liftWitt (L W:Plane≃ₗ[F] Plane) (Y:Plane→ₗ[F] Plane):Space≃ₗ[F] Space :=
  LinearEquiv.ofBijective (liftMap L W Y)
    ⟨liftMap_injective L W Y,Finite.surjective_of_injective (liftMap_injective L W Y)⟩

theorem liftWitt_quot (L W:Plane≃ₗ[F] Plane) (Y:Plane→ₗ[F] Plane) (k l w:Plane) :
    ((liftWitt L W Y ((k,l),w)).1.2,(liftWitt L W Y ((k,l),w)).2)=(L l,W w+Y l) := rfl

theorem lift_quotient (P:(Plane×Plane)≃ₗ[F] (Plane×Plane))
    (fixed:∀ w:Plane,(P (0,w)).1=0) :
    ∃ E:Space≃ₗ[F] Space,(∀ k l w,form (E ((k,l),w))=dot k l+anis w) ∧
      ∀ k l w,((E ((k,l),w)).1.2,(E ((k,l),w)).2)=P (l,w) := by
  let A:=P.toLinearMap.comp (LinearMap.inl F Plane Plane)
  let B:=P.toLinearMap.comp (LinearMap.inr F Plane Plane)
  let L:Plane→ₗ[F] Plane:=(LinearMap.fst F Plane Plane).comp A
  let Y:Plane→ₗ[F] Plane:=(LinearMap.snd F Plane Plane).comp A
  let W:Plane→ₗ[F] Plane:=(LinearMap.snd F Plane Plane).comp B
  have El (l w:Plane):P (l,w)=(L l,W w+Y l):=by
    conv_lhs => rw [show (l,w)=(l,0)+(0,w) by simp,map_add]
    apply Prod.ext
    · change (P (l,0)).1+(P (0,w)).1=(P (l,0)).1
      rw [fixed,add_zero]
    · change (P (l,0)).2+(P (0,w)).2=(P (0,w)).2+(P (l,0)).2
      rw [add_comm]
  have iW:Function.Injective W:=by
    intro a b e
    have eq:((0:Plane),a)=(0,b):=P.injective (by
      show P (0,a)=P (0,b)
      rw [El,El,map_zero L,map_zero Y,add_zero,add_zero,e])
    exact congrArg Prod.snd eq
  have surW:Function.Surjective W:=Finite.surjective_of_injective iW
  have iL:Function.Injective L:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro l e
    obtain ⟨w,y⟩:=surW (-(Y l))
    have h:P (l,w)=0:=by rw [El,e,y,neg_add_cancel]; rfl
    exact congrArg Prod.fst (P.map_eq_zero_iff.mp h)
  let L' := LinearEquiv.ofBijective L ⟨iL,Finite.surjective_of_injective iL⟩
  let W' := LinearEquiv.ofBijective W ⟨iW,surW⟩
  exact ⟨liftWitt L' W' Y,lift_preserves L' W' Y,fun k l w=>
    (liftWitt_quot L' W' Y k l w).trans (El l w).symm⟩

end Binary57.WittCoordinates
