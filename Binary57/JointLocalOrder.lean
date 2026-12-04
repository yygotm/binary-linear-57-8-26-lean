import Binary57.JointPriceCheck
import Binary57.RootPairContribution
namespace Binary57.LocalPrices.JointCheck
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 1900000

def baseOrder : Fin 4 ≃ Word 2 where
  toFun i:=![0,r01,r10,r11] i
  invFun u:=⟨(u 0).val*2+(u 1).val,by
    have a:((u 0).val)<2:=(u 0).val_lt
    have b:((u 1).val)<2:=(u 1).val_lt
    omega⟩
  left_inv:=by decide +kernel
  right_inv:=by decide +kernel

def sortedQuad (h:Word 2→Fin 5) (e:Fin 4≃Word 2):Quad :=
  (h (e 0),h (e 1),h (e 2),h (e 3))

def threeDirections (g:Group):Word 2:=![r01,r10,r11] g

theorem equal_sides : ∀ e:Fin 4≃Word 2,∃ P:Group≃Group,∀ g:Group,∀ i:Fin 4,
    (dot (threeDirections g) (e i)=dot (threeDirections g) (e 0)) ↔
      i=0 ∨ i=(P g).succ := by decide +kernel

theorem local_order (h:Word 2→Fin 5):
    ∃ e:Fin 4≃Word 2,(sortedQuad h e).1≤(sortedQuad h e).2.1 ∧
      (sortedQuad h e).2.1≤(sortedQuad h e).2.2.1 ∧
      (sortedQuad h e).2.2.1≤(sortedQuad h e).2.2.2 := by
  exact (by decide +kernel : ∀ h:Word 2→Fin 5,
    ∃ e:Fin 4≃Word 2,h (e 0)≤h (e 1) ∧ h (e 1)≤h (e 2) ∧ h (e 2)≤h (e 3)) h

theorem quad_max (h:Word 2→Fin 5) (e:Fin 4≃Word 2) :
    let num:=sortedQuad h e
    (num.1≤num.2.1 ∧ num.2.1≤num.2.2.1 ∧ num.2.2.1≤num.2.2.2) →
      ∀ x:Word 2,h x≤num.2.2.2 := by
  intro num row x
  obtain ⟨j,rfl⟩:=e.surjective x
  fin_cases j
  · exact row.1.trans (row.2.1.trans row.2.2)
  · exact row.2.1.trans row.2.2
  · exact row.2.2
  · exact le_rfl

theorem quad_sum (h:Word 2→Fin 5) (e:Fin 4≃Word 2):
    (sortedQuad h e).sum=∑ x:Word 2,(h x).val := by
  have eq := Fintype.sum_equiv e (fun i=>(h (e i)).val) (fun x=>(h x).val) (fun _=>rfl)
  rw [Fin.sum_univ_four] at eq
  simpa only [sortedQuad,Quad.sum,Quad.parts,List.sum_cons,List.sum_nil,add_zero,Nat.add_assoc] using eq

theorem pair_sum_sorted (a:Fin 4→ℕ) (j:Fin 3) :
    (∑ i:Fin 4,if i=0 ∨ i=j.succ then a i else 0)=a 0+a j.succ := by
  have nz:(0:Fin 4)≠j.succ:=by
    intro e
    have h:=congrArg Fin.val e
    simp [Fin.succ] at h
  have A:(Finset.univ.filter (fun i:Fin 4=>i=0 ∨ i=j.succ))={0,j.succ}:=by ext i; simp
  rw [←Finset.sum_filter,A,Finset.sum_pair nz]

theorem flip_min (z w:ℕ) (h:w≤z):min (z-w) (z-(z-w))=min w (z-w):=by
  rw [Nat.sub_sub_self h,min_comm]

theorem all_group_min (h:Word 2→Fin 5) (e:Fin 4≃Word 2) :
    ∃ P:Group≃Group,∀ g:Group,
      let j:=∑ x:Word 2,if dot (threeDirections g) x=1 then (h x).val else 0
      min j ((sortedQuad h e).sum-j)=(sortedQuad h e).groupMin (P g) := by
  obtain ⟨P,hp⟩:=equal_sides e
  refine ⟨P,fun g=>?_⟩
  dsimp only
  let J:=∑ x:Word 2, if dot (threeDirections g) x=1 then (h x).val else 0
  let K:=∑ x:Word 2, if dot (threeDirections g) x=dot (threeDirections g) (e 0) then (h x).val else 0
  have Q:K=(h (e 0)).val+(h (e ((P g).succ))).val:=by
    unfold K
    rw [←Fintype.sum_equiv e (fun i=>if dot (threeDirections g) (e i)=
      dot (threeDirections g) (e 0) then (h (e i)).val else 0) _ (fun _=>rfl)]
    simp only [hp,pair_sum_sorted]
  have sumK:(sortedQuad h e).groupMin (P g)=min K ((sortedQuad h e).sum-K):=by
    rw [Q]
    have h (u:Fin 3):
        (sortedQuad h e).first+(sortedQuad h e).parts[u.val+1]! =
        (h (e 0)).val+(h (e u.succ)).val:=by fin_cases u <;> rfl
    unfold Quad.groupMin
    rw [h]
  rw [sumK]
  change min J ((sortedQuad h e).sum-J)=_
  rcases Binary60.Low.bitCases (dot (threeDirections g) (e 0)) with z|o
  · have E:(sortedQuad h e).sum=J+K:=by
      rw [quad_sum,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _=>by
        change (h x).val=(if dot (threeDirections g) x=1 then (h x).val else 0)+
          (if dot (threeDirections g) x=dot (threeDirections g) (e 0) then (h x).val else 0)
        rw [z]
        rcases Binary60.Low.bitCases (dot (threeDirections g) x) with y|y <;> simp [y])
    rw [E,Nat.add_sub_cancel_left,Nat.add_sub_cancel_right,min_comm]
  · have E:K=J:=by unfold K J; rw [o]
    rw [E]

end Binary57.LocalPrices.JointCheck
