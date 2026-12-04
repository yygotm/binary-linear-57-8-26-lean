import Binary57.NineZeroTripleShape
import Binary57.NineSingularModelOrbit
namespace Binary57.NineZero.NineChart
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates PairNormal
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2100000

def exchange12 : Equiv.Perm (Fin 3) :=Equiv.swap 1 2

def flipPlane : Plane≃ₗ[F] Plane where
  toFun p:=![p 0+p 1,p 1]
  invFun p:=![p 0+p 1,p 1]
  left_inv:=by decide
  right_inv:=by decide
  map_add' p q:=by funext i; fin_cases i <;> simp [Pi.add_apply] <;> abel
  map_smul' a p:=by funext i; fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring

def flipDual : Plane≃ₗ[F] Plane where
  toFun p:=![p 0,p 0+p 1]
  invFun p:=![p 0,p 0+p 1]
  left_inv:=by decide
  right_inv:=by decide
  map_add' p q:=by funext i; fin_cases i <;> simp [Pi.add_apply] <;> abel
  map_smul' a p:=by funext i; fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring

def reverseCycle : Space≃ₗ[F] Space :=
  (flipPlane.prodCongr flipDual).prodCongr flipPlane

def shiftK : Space≃ₗ[F] Space where
  toFun x:=((x.1.1+row x.1.2,x.1.2),x.2)
  invFun x:=((x.1.1+row x.1.2,x.1.2),x.2)
  left_inv:=by decide +kernel
  right_inv:=by decide +kernel
  map_add' a b:=by
    have row_add : ∀ a b:Plane,row (a+b)=row a+row b:=by decide
    apply Prod.ext
    · apply Prod.ext
      · change a.1.1+b.1.1+row (a.1.2+b.1.2)=a.1.1+row a.1.2+(b.1.1+row b.1.2)
        rw [row_add]; abel
      · rfl
    · rfl
  map_smul' c a:=by
    have e:∀ c:F,∀ a:Plane,row (c • a)=c • row a:=by decide
    apply Prod.ext
    · apply Prod.ext
      · change c • a.1.1+row (c • a.1.2)=c • (a.1.1+row a.1.2)
        rw [e,smul_add]
      · rfl
    · rfl

theorem cycle_q : ∀ u:Space,WittCoordinates.form (reverseCycle u)=WittCoordinates.form u:=by decide +kernel
theorem shift_q : ∀ u:Space,WittCoordinates.form (shiftK u)=WittCoordinates.form u:=by decide +kernel

private theorem point_map (E:Space≃ₗ[F] Space) (p:Equiv.Perm (Fin 3)) (a b:Fin 3→Space)
    (law:∀ t,E (a t)=b (p t)) :
    (Finset.univ.image a).map E.toEquiv.toEmbedding=Finset.univ.image b :=by
  classical
  ext x
  simp only [Finset.mem_map,Finset.mem_image,Finset.mem_univ,true_and]
  change (∃ y,(∃ t,a t=y) ∧ E y=x) ↔∃ t,b t=x
  constructor
  · rintro ⟨y,⟨t,rfl⟩,e⟩
    exact ⟨p t,(law t).symm.trans e⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨s,rfl⟩:=p.surjective t
    exact ⟨a s,⟨s,rfl⟩,law s⟩

theorem reverse_triangle (one:Bool) (a b:F):
    (tripleCandidate one a b).map reverseCycle.toEquiv.toEmbedding=tripleCandidate one (a+1) b :=by
  unfold tripleCandidate
  rw [Finset.map_union,Finset.map_union]
  have first:∀ t:Fin 3,
      reverseCycle (((axes t,0),0):Space)=((axes (exchange12 t),0),0):=by decide +kernel
  have second:∀ (one:Bool) (a:F) (t:Fin 3),
      reverseCycle (leftCandidate one a t)=leftCandidate one (a+1) (exchange12 t):=by decide +kernel
  have third:∀ (one:Bool) (b:F) (t:Fin 3),
      reverseCycle (rightCandidate one b t)=rightCandidate one b (exchange12 t):=by decide +kernel
  rw [point_map reverseCycle exchange12 (fun t=>((axes t,0),0)) (fun t=>((axes t,0),0)) first,
    point_map reverseCycle exchange12 (leftCandidate one a) (leftCandidate one (a+1)) (second one a),
    point_map reverseCycle exchange12 (rightCandidate one b) (rightCandidate one b) (third one b)]

theorem shift_triangle (one:Bool) (a b:F):
    (tripleCandidate one a b).map shiftK.toEquiv.toEmbedding=tripleCandidate one (a+1) (b+1) :=by
  unfold tripleCandidate
  rw [Finset.map_union,Finset.map_union]
  have first:∀ t:Fin 3,shiftK (((axes t,0),0):Space)=((axes t,0),0):=by decide +kernel
  have second:∀ (one:Bool) (a:F) (t:Fin 3),
      shiftK (leftCandidate one a t)=leftCandidate one (a+1) t:=by decide +kernel
  have third:∀ (one:Bool) (b:F) (t:Fin 3),
      shiftK (rightCandidate one b t)=rightCandidate one (b+1) t:=by decide +kernel
  rw [point_map shiftK (Equiv.refl _) (fun t=>((axes t,0),0)) (fun t=>((axes t,0),0)) first,
    point_map shiftK (Equiv.refl _) (leftCandidate one a) (leftCandidate one (a+1)) (second one a),
    point_map shiftK (Equiv.refl _) (rightCandidate one b) (rightCandidate one (b+1)) (third one b)]

theorem canonical_triangle (one:Bool) (a b:F):
    ∃ E:Space≃ₗ[F] Space,(∀ u,WittCoordinates.form (E u)=WittCoordinates.form u) ∧
      (tripleCandidate one 0 0).map E.toEquiv.toEmbedding=tripleCandidate one a b :=by
  rcases Binary60.Low.bitCases a with rfl|rfl <;> rcases Binary60.Low.bitCases b with rfl|rfl
  · exact ⟨LinearEquiv.refl F Space,fun _=>rfl,by change (tripleCandidate one 0 0).map (Function.Embedding.refl Space)=_; rw [Finset.map_refl]⟩
  · refine ⟨reverseCycle.trans shiftK,fun u=> (shift_q _).trans (cycle_q _),?_⟩
    change (tripleCandidate one 0 0).map (reverseCycle.toEquiv.toEmbedding.trans
      shiftK.toEquiv.toEmbedding)=_
    rw [←Finset.map_map,reverse_triangle,shift_triangle]
    rfl
  · exact ⟨reverseCycle,cycle_q,reverse_triangle one 0 0⟩
  · exact ⟨shiftK,shift_q,shift_triangle one 0 0⟩

end Binary57.NineZero.NineChart
