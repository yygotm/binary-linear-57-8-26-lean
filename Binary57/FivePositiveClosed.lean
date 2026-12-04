import Binary57.FiveMarkedImage
import Binary57.FiveGramParity
import Binary57.FiveEllipticDescent
import Binary57.TwoMarkedFibres
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem five_no_single (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (top:∀ x:C,wt x.val≤44) (ub:delta C≠128)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=5): (nonsing C).card≠1 := by
  intro single
  obtain ⟨p,sing⟩:=Finset.card_eq_one.mp single
  have mp:p∈nonsing C:=by rw [sing]; exact Finset.mem_singleton_self _
  obtain ⟨G,hp⟩:=D.goodPoint_at hk hd ev hf hi top ub p mp
  obtain ⟨sum,even⟩:=D.five_marked_even hk hd ev hf hi top ub hr m ⟨p,mp⟩
  let E:=D.siteIndex m
  let t:Fin 5:=E.symm ⟨p,by rw [←marked_group D hr]; exact (Finset.mem_filter.mp mp).1⟩
  let S:=Equiv.swap (0:Fin 5) t
  let v (i:Fin 5):=D.node m (S i)
  let idx (i:Fin 5):=(E (S i)).val
  have perm:S 0=t:=Equiv.swap_apply_left _ _
  have idx0:idx 0=p:=by change (E (S 0)).val=p; rw [perm]; exact congrArg Subtype.val (E.apply_symm_apply _)
  have idxInj:Function.Injective idx:=fun _ _ e=>S.injective (E.injective (Subtype.ext e))
  have marked (i:Fin 5):idx i∈selected C:=by rw [marked_group D hr]; exact (E (S i)).property
  have qval (i:Fin 5):D.qBase (v i)=halfBit (rep C (idx i)).val:=by
    let w:=D.coords.symm (rep C (idx i))
    have h:=D.q_descends hk ev ub w.1 w.2
    have e:D.word w.1 w.2=rep C (idx i):=D.coords.apply_symm_apply _
    rw [e] at h; exact h.symm
  have profile (i:Fin 5):D.qBase (v i)=if i=0 then 1 else 0:=by
    rw [qval]; split_ifs with z
    · subst i; rw [idx0]; exact (Finset.mem_filter.mp mp).2
    · apply (Binary60.Low.bitCases _).resolve_right; intro one
      have j:idx i∈nonsing C:=Finset.mem_filter.mpr ⟨marked _,one⟩
      rw [sing,Finset.mem_singleton] at j; exact z (idxInj (j.trans idx0.symm))
  have z0:v 0=G.z:=by
    change D.frequency (idx 0)=G.z; rw [idx0,←hp]
    exact D.frequency_good hr G (Finset.mem_filter.mp (hp ▸ (Finset.mem_filter.mp mp).1)).2
  have wt4:wt (D.siteEval m (v 0))=4:=by rw [D.site_weight,z0]; exact (G.a_cases (Or.inl m)).1 m
  have diag:(D.siteEval m (v 0)) (S 0)=0:=(D.node_read hr m (S 0) _).trans (Symplectic.alternating ev _)
  have center (j:Fin 5) (nj:j≠0):D.quotientPair (v 0) (v j)=1:=by
    have nz:S j≠S 0:=fun e=>nj (S.injective e)
    have all:∀ (x:Word 5) (i j:Fin 5),wt x=4 → x i=0 → j≠i → x j=1:=by decide +kernel
    exact (dot_comm _ _).trans ((D.node_read hr m (S j) _).symm.trans (all _ _ _ wt4 diag nz))
  apply D.five_gram_not_single ev v ((Equiv.sum_comp S (D.node m)).trans ((D.node_sum m).trans sum)) profile center
  intro i j eq; apply S.injective; apply D.five_gram_rows hk hd ev hi ub hr m even; funext a
  obtain ⟨l,rfl⟩:=S.surjective a
  rw [Function.comp_apply,Function.comp_apply,D.node_read hr,D.node_read hr]
  exact (dot_comm _ _).trans ((congrFun eq l).trans (dot_comm _ _))

theorem five_positive_closed (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (m:D.nConst=5) (top:∀ x:C,wt x.val≤44):nonsing C=∅:=by
  apply Finset.card_eq_zero.mp
  have single:=D.five_no_single hk hd ev hf hi top (by omega) hr m
  by_contra! nz
  have many:2≤(nonsing C).card:=by omega
  exact D.elliptic_five_no_descent hk hd ev hf hi br hr m top
    (D.two_force_even hk hd ev hf hi top (by omega) hr (Or.inl m) many).2
    (D.descend_at_two_five hk hd ev hf hi top (by omega) hr m many)
end Binary57.Chart
