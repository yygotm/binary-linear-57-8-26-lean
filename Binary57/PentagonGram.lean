import Binary57.FiveFullGram
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks FiveAbstractGraph
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {C:BinaryCode 57} (D:Chart C 6 2) (m:D.nConst=5)

theorem pentagon_gram (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (onto:Function.Surjective (D.siteEval m)) :
    ∃ e:Equiv.Perm (Fin 5),∀ a b,D.quotientPair (D.markedAt m (e a)) (D.markedAt m (e b))=entry (candidate 2) a b := by
  obtain ⟨j,e,gram⟩:=D.five_full_gram m hk hd ev br hr onto
  obtain ⟨_,_,one⟩:=D.five_full_sum hk hd ev br hr m onto
  let v (i:Fin 5):Word 6:=D.markedAt m (e i)
  have q (i:Fin 5):D.qBase (v i)=0:=D.markedAt_q m hk ev (by omega) hr empty _
  have eq:(∑ i,v i)=D.markSum:=
    (Equiv.sum_comp e (D.markedAt m)).trans (D.markedAt_sum m)
  have eq2:D.qBase (v 0+v 1+v 2+v 3+v 4)=1:=by rw [←finite_five_mass v,eq,one]
  have g (a b:Fin 5):D.quotientPair (v a) (v b)=entry (candidate j) a b:=gram a b
  simp only [D.base_add_symm ev,q,zero_add,add_zero,map_add,LinearMap.add_apply,g] at eq2
  let r (t:Fin 3):F:=
    entry (candidate t) 0 1 + entry (candidate t) 0 2 + entry (candidate t) 1 2 +
    entry (candidate t) 0 3 + entry (candidate t) 1 3 + entry (candidate t) 2 3 +
    entry (candidate t) 0 4 + entry (candidate t) 1 4 + entry (candidate t) 2 4 + entry (candidate t) 3 4
  have v1 : r j=1:=by dsimp [r]; linear_combination eq2
  have force: ∀ j:Fin 3,r j=1→j=2 := by
    dsimp [r]; decide +kernel
  rw [force j v1] at gram
  exact ⟨e,gram⟩
end Binary57.Chart
