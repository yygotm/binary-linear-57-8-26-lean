import Binary57.ScalarSolve
import Binary57.QuadraticBasisExt
namespace Binary57.PentagonModel
open BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def q (x:Word 6):F:=x 0*x 1+x 1*x 2+x 2*x 3+x 3*x 4+x 4*x 0+x 0*x 5+x 5
def p (x y:Word 6):F:=
  x 0*y 1+x 1*y 0+x 1*y 2+x 2*y 1+x 2*y 3+x 3*y 2+x 3*y 4+x 4*y 3+x 4*y 0+x 0*y 4+x 0*y 5+x 5*y 0
def pair : Binary57.DualPair (Word 6) where
  toFun x :=
    { toFun := p x
      map_add' y z := by simp only [p,Pi.add_apply]; ring
      map_smul' a y := by simp only [p,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  map_add' x y := by
    apply LinearMap.ext; intro z; change p (x+y) z=p x z+p y z
    simp only [p,Pi.add_apply]; ring
  map_smul' a x := by
    apply LinearMap.ext; intro z; change p (a • x) z=a*p x z
    simp only [p,Pi.smul_apply,smul_eq_mul]; ring

theorem q_add (x y:Word 6):q (x+y)=q x+q y+pair x y := by
  change _=q x+q y+p x y
  simp only [q,p,Pi.add_apply]; ring

def mark (i:Fin 5):Word 6:=Isotropic.unit 6 i.castSucc
def v (x:Word 6):ℤ:=if x=0 then 0 else (∑ i:Fin 5,((p (mark i) x).val:ℤ))-2+2*(q x).val

theorem range : ∀ x:Word 6,0≤v x ∧ v x≤4 := by decide +kernel
theorem four : ∀ x:Word 6,v x=4→q x=1 ∧ (∑ i:Fin 5,(p (mark i) x).val)=4 := by decide +kernel
theorem square : (∑ x:Word 6,(v x)^2)=268 := by decide +kernel
end Binary57.PentagonModel
