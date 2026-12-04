import Binary57.PairwiseOneEval
import Binary57.NineSupportOdd
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem eval_points_onto_of_one {n:ℕ} (z:Fin n→Word 6) (hr:Module.finrank F (radical C)=2)
    (gram:∀ i j,D.quotientPair (z i) (z j)=if i=j then 0 else 1)
    (y:Word 6) (hit:∀ i,D.quotientPair (z i) y=1) :
    Function.Surjective (D.evalPoints z) := by
  apply D.eval_onto z hr
  apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
  intro a zero
  have e:=D.eval_combine z a y
  have r (i:Fin n):D.evalPoints z y i=1:=hit i
  rw [zero,map_zero,LinearMap.zero_apply,dot] at e
  simp only [r,mul_one] at e
  funext i
  exact (D.pairwise_one_relation z gram a zero i).trans e.symm

theorem eval_points_fibre {n:ℕ} (z:Fin n→Word 6) (onto:Function.Surjective (D.evalPoints z))
    (y:Word n) :
    (Finset.univ.filter (fun x=>D.evalPoints z x=y)).card=2^(6-n) := by
  let T:=D.evalPoints z
  have hk:T.range=⊤:=LinearMap.range_eq_top.mpr onto
  have dims:=T.finrank_range_add_finrank_ker
  rw [hk,finrank_top,Module.finrank_fin_fun,Module.finrank_fin_fun] at dims
  obtain ⟨v,hv⟩:=onto y
  have eq : {x:Word 6 // T x=T v} ≃ T.ker := T.toAddMonoidHom.fiberEquivKer v
  rw [←hv,←Fintype.card_subtype]
  change Fintype.card {x:Word 6 // T x=T v}=_
  rw [Fintype.card_congr eq,Module.card_eq_pow_finrank (K:=F)]
  change 2^Module.finrank F T.ker=2^(6-n)
  congr 1; omega
end Binary57.Chart
