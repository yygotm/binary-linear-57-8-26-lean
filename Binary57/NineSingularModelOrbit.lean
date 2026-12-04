import Binary57.NineAux28CanonicalSingular
import Binary57.BinaryScalarIndex
namespace Binary57.Chart.NineSing28
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates PairNormal
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2250000

def wittBits : Word 6 ≃ₗ[F] Space where
  toFun x:=((![x 0,x 1],![x 2,x 3]),![x 4,x 5])
  invFun u:=![u.1.1 0,u.1.1 1,u.1.2 0,u.1.2 1,u.2 0,u.2 1]
  left_inv x:=by funext i; fin_cases i <;> rfl
  right_inv u:=by
    apply Prod.ext
    · apply Prod.ext <;> (funext i; fin_cases i <;> rfl)
    · funext i; fin_cases i <;> rfl
  map_add' x y:=by
    apply Prod.ext
    · apply Prod.ext <;> (funext i; fin_cases i <;> rfl)
    · funext i; fin_cases i <;> rfl
  map_smul' a u:=by
    apply Prod.ext
    · apply Prod.ext <;> (funext i; fin_cases i <;> rfl)
    · funext i; fin_cases i <;> rfl

def fixedForm (x:Word 6):F:=WittCoordinates.form (wittBits x)
def fixedRegion (x:Word 6):Prop:=markRegion (wittBits x)
instance (x:Word 6):Decidable (fixedRegion x):=by unfold fixedRegion; infer_instance

 

def changeBasis (g:Fin 4):Word 6→ₗ[F] Word 6 :=
  let a:Fin 6→Word 6 := fun i=>pt (![![2,1,8,4,32,16],![1,2,6,9,16,32],
    ![1,2,21,8,16,33],![1,2,4,42,18,32]] g i)
  ∑ i:Fin 6,(LinearMap.proj i).smulRight (a i)

theorem involution (g:Fin 4) (x:Word 6):
    changeBasis g (changeBasis g x)=x :=
  (by decide +kernel : ∀ g:Fin 4,∀ x:Word 6,changeBasis g (changeBasis g x)=x) g x

def action (g:Fin 4):Word 6≃ₗ[F] Word 6 :=
  { changeBasis g with
    invFun := changeBasis g
    left_inv := involution g
    right_inv := involution g }

theorem action_fixed (g:Fin 4) (x:Word 6):
    fixedForm (action g x)=fixedForm x ∧ (fixedRegion (action g x)↔fixedRegion x) :=
  (by decide +kernel : ∀ g:Fin 4,∀ x:Word 6,
    fixedForm (changeBasis g x)=fixedForm x ∧ (fixedRegion (changeBasis g x)↔fixedRegion x)) g x

def reducePoint (x:Word 6):Word 6 :=
  let y:=if (x 2=0 ∧ x 3=1) ∨ (x 2=0 ∧ x 3=0 ∧ x 0=0 ∧ x 1=1)
    then action 0 x else x
  let z:=if y 2=1 ∧ y 4=1 then action 2 y else y
  let u:=if z 3=1 ∧ z 5=1 then action 3 z else z
  if u 2=1 ∧ u 1=1 then action 1 u else u

theorem representative : ∀ x:Word 6,x≠0→fixedForm x=0→¬fixedRegion x→
    reducePoint x=pt 1 ∨ reducePoint x=pt 3 ∨ reducePoint x=pt 37 ∨ reducePoint x=pt 12 :=
  by decide +kernel

theorem normalize_point (x:Word 6) (nz:x≠0) (sing:fixedForm x=0) (notIn:¬fixedRegion x):
    ∃ E:Word 6≃ₗ[F] Word 6,
      (∀ y,fixedForm (E y)=fixedForm y) ∧ (∀ y,fixedRegion (E y)↔fixedRegion y) ∧
      (E (pt 1)=x ∨ E (pt 3)=x ∨ E (pt 37)=x ∨ E (pt 12)=x) := by
  let I:=LinearEquiv.refl F (Word 6)
  let f := if (x 2=0 ∧ x 3=1) ∨ (x 2=0 ∧ x 3=0 ∧ x 0=0 ∧ x 1=1)
    then action 0 else I
  let y:=f x
  let g := if y 2=1 ∧ y 4=1 then action 2 else I
  let z:=g y
  let h := if z 3=1 ∧ z 5=1 then action 3 else I
  let u:=h z
  let j := if u 2=1 ∧ u 1=1 then action 1 else I
  let L:=f.trans (g.trans (h.trans j))
  have congr (p:Prop) [Decidable p] (n:Fin 4) (y:Word 6):
      fixedForm ((if p then action n else I) y)=fixedForm y ∧
        (fixedRegion ((if p then action n else I) y)↔fixedRegion y) := by
    split_ifs
    · exact action_fixed n y
    · exact ⟨rfl,Iff.rfl⟩
  have lf (w:Word 6):fixedForm (L w)=fixedForm w:=by
    change fixedForm (j (h (g (f w))))=fixedForm w
    exact (congr _ 1 _).1.trans ((congr _ 3 _).1.trans ((congr _ 2 _).1.trans (congr _ 0 _).1))
  have lr (w:Word 6):fixedRegion (L w)↔fixedRegion w:=by
    change fixedRegion (j (h (g (f w))))↔fixedRegion w
    exact (congr _ 1 _).2.trans ((congr _ 3 _).2.trans ((congr _ 2 _).2.trans (congr _ 0 _).2))
  have red:L x=reducePoint x:=by
    change j u=reducePoint x
    have ey:y=(if (x 2=0 ∧ x 3=1) ∨ (x 2=0 ∧ x 3=0 ∧ x 0=0 ∧ x 1=1)
        then action 0 x else x):=by unfold y f; split_ifs <;> rfl
    have ez:z=(if y 2=1 ∧ y 4=1 then action 2 y else y):=by unfold z g; split_ifs <;> rfl
    have eu:u=(if z 3=1 ∧ z 5=1 then action 3 z else z):=by unfold u h; split_ifs <;> rfl
    have ej:j u=(if u 2=1 ∧ u 1=1 then action 1 u else u):=by unfold j; split_ifs <;> rfl
    rw [ej,eu,ez,ey]
    rfl
  have first (p:ℕ) (h:reducePoint x=pt p):L.symm (pt p)=x :=by
    rw [←h,←red,L.symm_apply_apply]
  refine ⟨L.symm,fun y=>?_,fun y=>?_,?_⟩
  · have e:=lf (L.symm y)
    rw [L.apply_symm_apply] at e
    exact e.symm
  · have e:=lr (L.symm y)
    rw [L.apply_symm_apply] at e
    exact e.symm
  · rcases representative x nz sing notIn with e|e|e|e
    · exact Or.inl (first _ e)
    · exact Or.inr (Or.inl (first _ e))
    · exact Or.inr (Or.inr (Or.inl (first _ e)))
    · exact Or.inr (Or.inr (Or.inr (first _ e)))

end Binary57.Chart.NineSing28
