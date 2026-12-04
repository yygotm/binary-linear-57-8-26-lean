import Binary57.FiveRankFourStats
import Binary57.QuadraticBasisExt
namespace Binary57.FiveRankFour
open BinaryBasics CodeArithmetic Chart ScalarLinear
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def fullQ (x:Word 6):F:=q x+x 0*x 2+x 0*x 3+x 1*x 2+x 1*x 3
def modelQ (complete:Bool) (x:Word 6):F:=if complete then fullQ x else q x
def modelB (complete:Bool) (x y:Word 6):F:=
  x 0*y 1+x 1*y 0+x 2*y 3+x 3*y 2+x 4*y 5+x 5*y 4+
    (if complete then x 0*y 2+x 2*y 0+x 0*y 3+x 3*y 0+x 1*y 2+x 2*y 1+x 1*y 3+x 3*y 1 else 0)
def modelPair (complete:Bool):DualPair (Word 6) where
  toFun x :=
    { toFun := modelB complete x
      map_add' y z := by cases complete <;> simp only [modelB,Pi.add_apply,ite_true,ite_false,Bool.false_eq_true] <;> ring
      map_smul' b y := by cases complete <;> simp only [modelB,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,ite_true,ite_false,Bool.false_eq_true] <;> ring }
  map_add' x y := by
    apply LinearMap.ext; intro z
    change modelB complete (x+y) z=modelB complete x z+modelB complete y z
    cases complete <;> simp only [modelB,Pi.add_apply,ite_true,ite_false,Bool.false_eq_true] <;> ring
  map_smul' b x := by
    apply LinearMap.ext; intro z
    change modelB complete (b • x) z=b*modelB complete x z
    cases complete <;> simp only [modelB,Pi.smul_apply,smul_eq_mul,ite_true,ite_false,Bool.false_eq_true] <;> ring

theorem modelQ_add (t:Bool) (x y:Word 6):
    modelQ t (x+y)=modelQ t x+modelQ t y+modelPair t x y := by
  change _=_+modelB t x y
  cases t <;> simp only [modelQ,modelB,fullQ,q,Pi.add_apply,ite_true,ite_false,Bool.false_eq_true] <;> ring

theorem complete_sum : (∑ x:Word 6,sign (modelQ true x))=8 := by decide +kernel
end Binary57.FiveRankFour
