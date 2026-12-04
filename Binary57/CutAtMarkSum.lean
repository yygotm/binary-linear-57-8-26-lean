import Binary57.ThirtySixGeometry
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
variable {C:BinaryCode 57} (D:Chart C 6 2)

 
theorem cut_at_sum (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (hi:Function.Injective (column C)) (empty:nonsing C=∅)
    (h:ℕ) (lower:5≤h) (upper:h≤7) (u:Word 6)
    (cut:∀ p,D.signedMarks h p=if p∈D.outside u then 1 else 0) :
    D.qBase D.markSum=0 ∧ D.quotientPair u D.markSum=(if h=6 then 0 else 1) := by
  have atS:=cut D.markSum
  have qS:D.qBase D.markSum=0:=by
    apply (Binary60.Low.bitCases _).resolve_right; intro q
    have mark:=D.mark_singular hk ev br hi hr empty D.markSum q
    simp only [signedMarks,mark,atom,ite_true,mul_one,outside,Finset.mem_filter,
      Finset.mem_univ,true_and,q,one_ne_zero,false_and,ite_false] at atS
    interval_cases h <;> norm_num [eps] at atS
  refine ⟨qS,?_⟩
  have expr:D.planeMarkMass D.markSum+eps h=(if D.quotientPair u D.markSum=1 then 1 else 0):=by
    simpa only [signedMarks,atom,ite_true,mul_one,outside,Finset.mem_filter,Finset.mem_univ,true_and,qS] using atS
  have b:=D.mark_mass_indicator hi hr D.markSum
  have opt : D.planeMarkMass D.markSum=0 ∨ D.planeMarkMass D.markSum=1 := by split_ifs at b <;> omega
  rcases Binary60.Low.bitCases (D.quotientPair u D.markSum) with bit|bit <;>
    interval_cases h <;> simp only [bit] at expr ⊢ <;>
    norm_num [eps,zero_ne_one] at expr ⊢ <;> omega
end Binary57.Chart
