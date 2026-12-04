import Binary57.FiveGramModel
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {C:BinaryCode 57} (D:Chart C 6 2) (m:D.nConst=5)

theorem base_add_symm (ev:∀ x:C,2∣wt x.val) (x y:Word 6) :
    D.qBase (x+y)=D.qBase x+D.qBase y+D.quotientPair x y :=
  (D.base_add ev x y).trans (congrArg (fun t:F=>D.qBase x+D.qBase y+t) (dot_comm _ _))

theorem finite_five_mass (v:Fin 5→Word 6) :
    ∑ i,v i=v 0+v 1+v 2+v 3+v 4 := by simp [Fin.sum_univ_succ,add_assoc]

theorem five_gram_even_model (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (even:∀ y,2∣D.aConst y) :
    ∃ (j:Fin 3) (e:Equiv.Perm (Fin 5)),j≠2 ∧ ∀ i a,
      D.quotientPair (D.markedAt m (e i)) (D.markedAt m (e a))=
        FiveAbstractGraph.entry (FiveAbstractGraph.candidate j) i a := by
  obtain ⟨j,e,row⟩:=D.five_gram_model m hk hd ev ub hr even
  refine ⟨j,e,?_⟩
  refine ⟨?_,row⟩
  rintro rfl
  let v (i:Fin 5):Word 6:=D.markedAt m (e i)
  have q (i:Fin 5):D.qBase (v i)=0:=D.markedAt_q m hk ev ub hr empty _
  have eq:(∑ i,v i)=0:=
    (Equiv.sum_comp e (D.markedAt m)).trans (D.five_span_sum_zero m hr even)
  have eq2:D.qBase (v 0+v 1+v 2+v 3+v 4)=0:=by rw [←finite_five_mass v,eq]; simp [qBase,halfBit]
  have gram (i j:Fin 5):D.quotientPair (v i) (v j)=FiveAbstractGraph.entry (FiveAbstractGraph.candidate 2) i j:=row i j
  simp only [D.base_add_symm ev,q,zero_add,add_zero,map_add,LinearMap.add_apply,gram] at eq2
  exact (by decide : ¬(
    FiveAbstractGraph.entry (FiveAbstractGraph.candidate 2) 0 1 +
    FiveAbstractGraph.entry (FiveAbstractGraph.candidate 2) 0 2 +
    FiveAbstractGraph.entry (FiveAbstractGraph.candidate 2) 1 2 +
    FiveAbstractGraph.entry (FiveAbstractGraph.candidate 2) 0 3 +
    FiveAbstractGraph.entry (FiveAbstractGraph.candidate 2) 1 3 +
    FiveAbstractGraph.entry (FiveAbstractGraph.candidate 2) 2 3 +
    FiveAbstractGraph.entry (FiveAbstractGraph.candidate 2) 0 4 +
    FiveAbstractGraph.entry (FiveAbstractGraph.candidate 2) 1 4 +
    FiveAbstractGraph.entry (FiveAbstractGraph.candidate 2) 2 4 +
    FiveAbstractGraph.entry (FiveAbstractGraph.candidate 2) 3 4 = 0)) (by linear_combination eq2)
end Binary57.Chart
