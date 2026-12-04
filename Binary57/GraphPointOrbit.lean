import Binary57.NineSingularModelOrbit
namespace Binary57.Chart.Graph28
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates PairNormal
open NineSing28
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2450000

def selected (x:Word 6):Prop :=
  fixedForm x=0 ∧ (wittBits x).2≠0 ∧ (wittBits x).2≠(wittBits x).1.2

instance (x:Word 6):Decidable (selected x):=by unfold selected; infer_instance

 

def matrix (g:Fin 4):Word 6→ₗ[F] Word 6 :=
  ∑ i:Fin 6,(LinearMap.proj i).smulRight
    (pt (![![2,1,8,4,32,16],![3,2,4,12,16,48],![1,2,6,9,16,32],
      ![1,2,21,43,18,33]] g i))

def inverse (g:Fin 4) (x:Word 6):Word 6:=matrix g (matrix g (matrix g x))
theorem inverse_left : ∀ g:Fin 4,∀ x:Word 6,inverse g (matrix g x)=x:=by decide +kernel
theorem inverse_right : ∀ g:Fin 4,∀ x:Word 6,matrix g (inverse g x)=x:=by decide +kernel

def action (g:Fin 4):Word 6≃ₗ[F] Word 6 :=
  {matrix g with invFun:=inverse g,left_inv:=inverse_left g,right_inv:=inverse_right g}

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

def seed (i:Fin 3):Word 6:=pt (![37,1,4] i)

def reach (i:Fin 3) (gs:List (Fin 4)) :Word 6:=move gs (seed i)

 

def path (i:Fin 3) (x:Word 6) : Option (List (Fin 4)) :=
  (![ #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some [0], some [0, 2], none, some [0, 1, 2], some [0, 1], none, none, none, none, none, none, some [], none, some [2], none, none, none, none, none, some [0, 1, 0], some [0, 1, 3], none, none, none, none, none, none, some [3], none, some [1], none, none, some [3, 0], some [0, 3], none, none, none, none],
    #[none, some [], some [0], some [1], none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
    #[none, none, none, none, some [], none, some [2], none, some [0], some [0, 2], none, none, some [0, 1], none, none, some [0, 1, 2], none, none, none, none, none, some [3], none, some [2, 3], none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some [3, 0], some [0, 3], none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some [0, 3, 1], some [0, 1, 3], none] ] i)[idx x]!

def PathOk (i:Fin 3) (x:Word 6):Prop :=
  match path i x with
  | none=>True
  | some gs=>reach i gs=x

instance (i:Fin 3) (x:Word 6):Decidable (PathOk i x):=by
  unfold PathOk
  split <;> infer_instance

theorem path_correct : ∀ i:Fin 3,∀ x:Word 6, PathOk i x :=by decide +kernel

theorem path_inside : ∀ x:Word 6,selected x→(path 0 x).isSome=true :=by decide +kernel

theorem path_outside : ∀ x:Word 6,x≠0→fixedForm x=0→¬selected x→
    (path 1 x).isSome=true ∨ (path 2 x).isSome=true :=by decide +kernel

theorem point_transport (i:Fin 3) (x:Word 6) (h:(path i x).isSome=true):
    ∃ E:Word 6≃ₗ[F] Word 6,(∀ y,fixedForm (E y)=fixedForm y) ∧
      (∀ y,selected (E y)↔selected y) ∧ E (seed i)=x :=by
  cases he:path i x with
  | none => rw [he] at h; contradiction
  | some gs =>
    have eq:=path_correct i x
    rw [PathOk,he] at eq
    exact ⟨move gs,fun y=>(move_law gs y).1,fun y=>(move_law gs y).2,eq⟩

end Binary57.Chart.Graph28
