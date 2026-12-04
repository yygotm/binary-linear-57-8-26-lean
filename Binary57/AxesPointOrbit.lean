import Binary57.SixAuxAxesNormal
import Binary57.NineSingularModelOrbit
namespace Binary57.Chart.Axes28
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates PairNormal
open NineSing28 SixGrid28
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2150000

def selected (x:Word 6):Prop :=
  fixedForm x=0 ∧ grid (axesCoordinates ((wittBits x).1.2,(wittBits x).2))

instance (x:Word 6):Decidable (selected x):=by unfold selected; infer_instance

 

def matrix (g:Fin 4):Word 6→ₗ[F] Word 6 :=
  ∑ i:Fin 6,(LinearMap.proj i).smulRight
    (pt (![![2,1,8,4,32,16],![1,2,6,9,16,32],
      ![1,2,21,8,16,33],![1,2,4,42,18,32]] g i))

theorem square : ∀ g:Fin 4,∀ x:Word 6,matrix g (matrix g x)=x:=by decide +kernel

def action (g:Fin 4):Word 6≃ₗ[F] Word 6 :=
  {matrix g with invFun:=matrix g,left_inv:=square g,right_inv:=square g}

theorem action_law : ∀ g:Fin 4,∀ x:Word 6,
    fixedForm (action g x)=fixedForm x ∧ (selected (action g x)↔selected x) :=by decide +kernel

def move : List (Fin 4)→Word 6≃ₗ[F] Word 6
  | []=>LinearEquiv.refl F (Word 6)
  | g::gs=>(action g).trans (move gs)

theorem move_law (gs:List (Fin 4)) (x:Word 6):
    fixedForm (move gs x)=fixedForm x ∧ (selected (move gs x)↔selected x) :=by
  induction gs generalizing x with
  | nil => exact ⟨rfl,Iff.rfl⟩
  | cons g gs ih =>
    exact ⟨(ih _).1.trans (action_law g x).1,(ih _).2.trans (action_law g x).2⟩

def path (x:Word 6) : List (Fin 4) :=
  let a:List (Fin 4):=if x 2=0 ∧ x 3=1 then [0] else []
  let y:=move a x
  let b:List (Fin 4):=if y 2=1 ∧ y 4=1 then [2] else []
  let z:=move b y
  let c:List (Fin 4):=if z 3=1 ∧ z 5=1 then [3] else []
  let u:=move c z
  let d:List (Fin 4):=if u 1=1 then [1] else []
  a++b++c++d

def seed (i:Fin 2):Word 6:=pt (![37,12] i)

theorem path_ok : ∀ x:Word 6, selected x→move (path x) x=seed 0 ∨ move (path x) x=seed 1 :=by
  decide +kernel

theorem point_transport (x:Word 6) (h:selected x):
    ∃ (i:Fin 2) (E:Word 6≃ₗ[F] Word 6),(∀ y,fixedForm (E y)=fixedForm y) ∧
      (∀ y,selected (E y)↔selected y) ∧ E (seed i)=x :=by
  let t:=move (path x)
  have f (y:Word 6):fixedForm (t.symm y)=fixedForm y :=by
    have p:=(move_law (path x) (t.symm y)).1
    change fixedForm (t (t.symm y))=fixedForm (t.symm y) at p
    rwa [t.apply_symm_apply,eq_comm] at p
  have g (y:Word 6):selected (t.symm y)↔selected y :=by
    have p:=(move_law (path x) (t.symm y)).2
    change selected (t (t.symm y))↔selected (t.symm y) at p
    rwa [t.apply_symm_apply,iff_comm] at p
  rcases path_ok x h with e|e
  · exact ⟨0,t.symm,f,g,t.symm_apply_eq.mpr e.symm⟩
  · exact ⟨1,t.symm,f,g,t.symm_apply_eq.mpr e.symm⟩

end Binary57.Chart.Axes28
