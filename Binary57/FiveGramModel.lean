import Binary57.FiveSpanRelations
namespace Binary57.FiveAbstractGraph
open Binary58 BinaryBasics CodeArithmetic Marks Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def encode (p:V→V→F):Word 10:=![p 0 1,p 0 2,p 0 3,p 0 4,p 1 2,p 1 3,p 1 4,p 2 3,p 2 4,p 3 4]
theorem decode (p:V→V→F) (diag:∀ i,p i i=0) (sym:∀ i j,p i j=p j i) (i j:V) :
    entry (encode p) i j=p i j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact (diag _).symm | exact sym _ _

end Binary57.FiveAbstractGraph

namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {C:BinaryCode 57} (D:Chart C 6 2) (m:D.nConst=5)

theorem five_gram_model (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) (hr:Module.finrank F (radical C)=2)
    (even:∀ y,2∣D.aConst y) :
    ∃ (j:Fin 3) (e:Equiv.Perm (Fin 5)),∀ i a,
      D.quotientPair (D.markedAt m (e i)) (D.markedAt m (e a))=
        FiveAbstractGraph.entry (FiveAbstractGraph.candidate j) i a := by
  let p (i j:Fin 5):F := D.quotientPair (D.markedAt m i) (D.markedAt m j)
  let b:=FiveAbstractGraph.encode p
  have alt (i:Fin 5):p i i=0:=Symplectic.alternating ev (D.word (D.markedAt m i) 0)
  have sy (i j:Fin 5):p i j=p j i:=dot_comm _ _
  have pr (u:Word 5) (i:Fin 5) :
      FiveAbstractGraph.rows b u i=D.quotientPair (D.markedAt m i) (D.fiveSpan m u) := by
    change (∑ j:Fin 5,FiveAbstractGraph.entry b i j*u j)=_
    simp only [b,FiveAbstractGraph.decode p alt sy,sy i]
    rw [show D.quotientPair (D.markedAt m i) (D.fiveSpan m u)=D.quotientPair (D.fiveSpan m u) (D.markedAt m i)
      from dot_comm _ _,D.fiveSpan_pair m hr]
    simp only [dot,D.markedAt_eval m hr,p,mul_comm]
  have ones:FiveAbstractGraph.rows b (fun _=>1)=0:=by
    funext i; rw [pr,show D.fiveSpan m (fun _=>1)=0 from by
      simp only [fiveSpan,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,one_smul]
      exact D.five_span_sum_zero m hr even,map_zero]
    rfl
  have ker (u:Word 5) (h:FiveAbstractGraph.rows b u=0) : u=0 ∨ u=(fun _=>1) := by
    apply D.five_gram_kernel m hk hd ev ub hr even u
    intro i; rw [←pr,h]; rfl
  obtain ⟨j,e,rel⟩:=FiveAbstractGraph.graph_models b ones ker
  exact ⟨j,e,fun i a=>(FiveAbstractGraph.decode p alt sy (e i) (e a)).symm.trans (rel i a)⟩
end Binary57.Chart
