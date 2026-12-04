import Binary57.ThirteenFiveChecks

namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2250000

def checkCount (a b:Word 8) (i:Fin 4):ℕ:=
  (Finset.univ.filter (fun k=>EightOdd.label a b k=i)).card

theorem check_count_total (a b:Word 8):∑ i,checkCount a b i=8:=
  (Finset.card_eq_sum_card_fiberwise (s:=(Finset.univ:Finset (Fin 8)))
    (t:=(Finset.univ:Finset (Fin 4))) (f:=EightOdd.label a b)
    (fun _ _=>Finset.mem_univ _)).symm

theorem two_check_counts (a b:Word 8) (i j:Fin 4) (ne:i≠j):
    ((Finset.univ:Finset (Fin 8)).filter (fun k=>EightOdd.label a b k=i∨EightOdd.label a b k=j)).card=
      checkCount a b i+checkCount a b j:=by
  let A:Finset (Fin 8):=Finset.univ.filter (fun k=>EightOdd.label a b k=i)
  let B:Finset (Fin 8):=Finset.univ.filter (fun k=>EightOdd.label a b k=j)
  have d:Disjoint A B:=by
    rw [Finset.disjoint_left]
    intro x x1 x2
    exact ne ((Finset.mem_filter.mp x1).2.symm.trans (Finset.mem_filter.mp x2).2)
  have e:Finset.univ.filter (fun k=>EightOdd.label a b k=i∨EightOdd.label a b k=j)=A∪B:=by
    ext k
    simp only [A,B,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  rw [e,Finset.card_union_of_disjoint d]
  rfl

theorem check_multiplicities (a:Fin 4→ℕ) (sz:(∑ i,a i)=8)
    (lo:∀ i j:Fin 4,i≠j → 3≤a i+a j):
    (∀ i,a i=2)∨(List.ofFn a).Perm [1,2,2,3]:=by
  have u:∀ a∈EightOdd.distribution 8,(∀ i j:Fin 4,i≠j → 3≤a i+a j)→
      (∀ i,a i=2)∨(List.ofFn a).Perm [1,2,2,3]:=by decide +kernel
  exact u a (EightOdd.distribution_complete 8 a sz) lo

theorem both_checks_even (a b:Word 8) (h:∀ i,checkCount a b i=2):
    dot a fullEight=0 ∧ dot b fullEight=0:=by
  have c (x:Word 8) (j k:Fin 4) (ne:j≠k)
      (law:∀ i:Fin 8,x i≠0↔EightOdd.label a b i=j∨EightOdd.label a b i=k):
      dot x fullEight=0:=by
    have e:wt x=checkCount a b j+checkCount a b k:=by
      rw [←two_check_counts a b j k ne]
      unfold wt hammingNorm
      congr 1
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,law]
    rw [dot_comm,eight_parity,e,h j,h k]
    decide
  refine ⟨c a 1 3 (by decide) (fun i=>?_ ),c b 2 3 (by decide) (fun i=>?_ )⟩
  · rw [←Fin.val_inj,←Fin.val_inj]
    exact (by decide : ∀ a b:F,a≠0↔a.val+2*b.val=1∨a.val+2*b.val=3) _ _
  · rw [←Fin.val_inj,←Fin.val_inj]
    exact (by decide : ∀ a b:F,b≠0↔a.val+2*b.val=2∨a.val+2*b.val=3) _ _

variable {C:BinaryCode 57} (D:Chart C 6 2) (T:ExcessEvaluation D 8)

theorem thirteen_rank_five_sizes (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (L:Submodule F (Word 6))
    (dim:Module.finrank F T.eval.range=5) (even:∀ x,2∣wt (T.eval x))
    (par:∀ x,halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1))
    (lawO:∀ p∉L,(wt (T.eval p):ℤ)=2+2*((D.qBase p).val:ℤ)+4*D.signedMarks 6 p):
    ∃ a b:Word 8, (∀ x:Word 8,x∈T.eval.range↔dot fullEight x=0∧dot a x=0∧dot b x=0) ∧
      (List.ofFn (checkCount a b)).Perm [1,2,2,3]:=by
  obtain ⟨a,b,checks,lo⟩:=D.three_checks T hr dim even
  have hh:=check_multiplicities (checkCount a b) (check_count_total a b) (fun i j n=>by
    rw [←two_check_counts a b i j n]
    exact lo i j n)
  refine ⟨a,b,checks,hh.resolve_left (fun e=>?_ )⟩
  have ab:=both_checks_even a b e
  have u:fullEight∈T.eval.range:=(checks _).mpr ⟨by decide,ab.1,ab.2⟩
  obtain ⟨x,w⟩:=u
  exact (by decide : eps 6≠1) (D.aux24_full_is_sum hk ev hi br hr empty 6 T L even par lawO x w).2.1

end Binary57.Chart
