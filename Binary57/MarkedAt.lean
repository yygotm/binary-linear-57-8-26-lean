import Binary57.FiveFullSum
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {C:BinaryCode 57} (D:Chart C 6 2) {n:ℕ} (m:D.nConst=n)

noncomputable def markedAt (i:Fin n):Word 6:=D.frequency (D.siteIndex m i).val

theorem markedAt_mark (hr:Module.finrank F (radical C)=2) (i:Fin n):marked C (D.siteIndex m i).val := by
  have m':(D.siteIndex m i).val∈selected C:=by rw [marked_group D hr]; exact (D.siteIndex m i).property
  exact (Finset.mem_filter.mp m').2

theorem markedAt_eval (hr:Module.finrank F (radical C)=2) (i:Fin n) (y:Word 6) :
    D.siteEval m y i=D.quotientPair (D.markedAt m i) y :=
  D.phase_frequency _ (D.markedAt_mark m hr i) y

theorem markedAt_ne (hf:full C) (hr:Module.finrank F (radical C)=2) (i:Fin n):
    D.markedAt m i≠0 := D.frequency_ne hf _ (D.markedAt_mark m hr i)
theorem markedAt_inj (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2) :
    Function.Injective (D.markedAt m) := by
  intro a b h
  apply (D.siteIndex m).injective; apply Subtype.ext
  exact D.frequency_inj hi _ _ (D.markedAt_mark m hr a) (D.markedAt_mark m hr b) h

theorem markedAt_q (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (i:Fin n) :
    D.qBase (D.markedAt m i)=0 := by
  let p:Fin 57:=(D.siteIndex m i).val
  apply (Binary60.Low.bitCases _).resolve_right
  intro o
  let x := D.coords.symm (rep C p)
  have ex:D.word x.1 x.2=rep C p:=D.coords.apply_symm_apply _
  have n:D.qBase x.1=halfBit (rep C p).val := by
    rw [←ex,D.q_descends hk ev ub]
  have mb:p∈nonsing C:=Finset.mem_filter.mpr
    ⟨by rw [marked_group D hr]; exact (D.siteIndex m i).property,n.symm.trans o⟩
  rw [empty] at mb; exact Finset.notMem_empty _ mb

theorem markedAt_sum : (∑ i:Fin n,D.markedAt m i)=D.markSum := by
  unfold markSum
  exact (Equiv.sum_comp (D.siteIndex m) (fun i:D.group 0=>D.frequency i.val)).trans
    (Finset.sum_coe_sort (D.group 0) D.frequency)
end Binary57.Chart
