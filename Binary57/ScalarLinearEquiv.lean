import Binary57.ScalarSplit
namespace Binary57.LocalPrices
open BinaryBasics CodeArithmetic
open scoped BigOperators
def sliceBasis (basis:Fin 5→Word 6) (a:Word 6) : (Word 5×F)→ₗ[F] Word 6 where
  toFun y := (∑ i:Fin 5,y.1 i • basis i)+y.2 • a
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' c y := by
    change (∑ i:Fin 5,(c*y.1 i) • basis i)+(c*y.2) • a=_
    rw [RingHom.id_apply,smul_add,Finset.smul_sum,←mul_smul]
    congr 1
    exact Finset.sum_congr rfl (fun i _=>mul_smul c (y.1 i) (basis i))
end Binary57.LocalPrices
