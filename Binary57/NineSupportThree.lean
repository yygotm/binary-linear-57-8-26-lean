import Binary57.AffineEightBalance
import Binary57.FiveEvenGramModel
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem nine_support_eight_three (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (top:∀ x:C,wt x.val≤44) (three:(nonsing C).card=3) :
    D.goodSupport.card=8 := by
  let S:=D.nsSites
  let F0:=D.goodSupport
  let O:=D.outsideSupport
  obtain ⟨inside,ns,one,aff⟩:=D.nsSites_structure hk hd ev hf hi br hr m top
  have s3:S.card=3:=(D.nsSites_card hi).trans three
  let e:Fin 3≃S:=(Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans s3)).symm
  let z (i:Fin 3):Word 6:=(e i).val
  let r:=z 0+z 1+z 2
  have qr:D.qBase r=0:=by
    have q (i:Fin 3):D.qBase (z i)=1:=ns _ (e i).property
    have different (i j:Fin 3) (h:i≠j):z i≠z j:=(Subtype.val_injective.comp e.injective).ne h
    have op (i j:Fin 3) (h:i≠j):D.quotientPair (z i) (z j)=1:=one _ (e i).property _ (e j).property (different i j h)
    dsimp only [r]
    rw [D.base_add_symm ev,D.base_add_symm ev,q,q,q,map_add,LinearMap.add_apply,
      op 0 1 (by decide),op 0 2 (by decide),op 1 2 (by decide)]
    decide
  have perp (i:Fin 3):D.quotientPair (z i) r=0:=by
    have rows (a b:Fin 3):D.quotientPair (z a) (z b)=if a=b then 0 else 1 := by
      by_cases eq:a=b
      · subst b; exact (Symplectic.alternating ev (D.word (z a) 0)).trans (if_pos rfl).symm
      · rw [if_neg eq]; exact one _ (e a).property _ (e b).property ((Subtype.val_injective.comp e.injective).ne eq)
    simp only [r,map_add,rows]
    exact (by decide : ∀ i:Fin 3,(if i=0 then (0:F) else 1)+(if i=1 then 0 else 1)+(if i=2 then 0 else 1)=0) i
  let A:=Finset.univ.filter (fun x=>D.evalPoints z x=(fun _=>1))
  obtain ⟨o,_⟩:=D.nine_outside_card hk hd ev hf hi br hr m top
  rw [three] at o
  obtain ⟨lo,par,fs⟩:=D.support_moments ev hr
  change 8≤F0.card at lo
  change 2∣F0.card at par
  change O.card+3+1=F0.card at o
  have sub:O⊆A:=by
    intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,funext fun i=>?_⟩
    have t:=Finset.mem_sdiff.mp hy
    exact aff _ t.1 (fun q=>t.2 (Finset.mem_insert.mpr (Or.inl q)))
      (fun q=>t.2 (Finset.mem_insert_of_mem q)) _ (e i).property
  have e8:A.card=8:=by
    obtain ⟨x,mx⟩:=Finset.card_pos.mp (show 0<O.card by omega)
    apply D.eval_points_fibre z _ (fun _=>1)
    have hg (i j:Fin 3):D.quotientPair (z i) (z j)=if i=j then 0 else 1:=by
      by_cases eq:i=j
      · subst j; rw [if_pos rfl]; exact Symplectic.alternating ev (D.word (z i) 0)
      · rw [if_neg eq]; exact one _ (e i).property _ (e j).property ((Subtype.val_injective.comp e.injective).ne eq)
    exact D.eval_points_onto_of_one z hr hg x (congrFun (Finset.mem_filter.mp (sub mx)).2)
  have hitR (x:Word 6) (mx:x∈A):D.quotientPair r x=1:=by
    have g (i:Fin 3):D.quotientPair (z i) x=1:=congrFun (Finset.mem_filter.mp mx).2 i
    simp only [r,map_add,LinearMap.add_apply,g 0,g 1,g 2]; decide
  have rn:r≠0:=by
    intro eq
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<A.card by omega)
    have t:=hitR x hx
    rw [eq,map_zero,LinearMap.zero_apply] at t
    exact zero_ne_one t
  have closed (x:Word 6) (mx:x∈A):x+r∈A:=by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,funext fun i=>?_⟩
    change D.quotientPair (z i) (x+r)=1
    rw [map_add,perp i,add_zero]
    exact congrFun (Finset.mem_filter.mp mx).2 i
  have swap (x:Word 6) (mx:x∈A):D.qBase (x+r)=D.qBase x+1:=by
    rw [D.base_add ev,qr,add_zero,hitR x mx]
  obtain ⟨quad4,az⟩:=D.affine_eight_balance A r e8 closed swap
  have rsum:(∑ x∈S,x)=r:=by
    rw [←Finset.sum_coe_sort]
    have j:=Equiv.sum_comp e (fun x:S=>x.val)
    change (∑ i:Fin 3,z i)=_ at j
    rw [Fin.sum_univ_three] at j
    exact j.symm
  have z0:(0:Word 6)∉S:=by intro h; have x:=ns _ h; simp [qBase,halfBit] at x
  have ins:insert 0 S⊆F0:=by
    intro y hy; rcases Finset.mem_insert.mp hy with rfl|h
    · change (0:Word 6)∈D.goodSupport
      unfold goodSupport
      apply Binary60.Low.mem_supp.mpr
      change heightParity (D.coords (0:Word 6×Word 2)).val≠0
      rw [map_zero]; norm_num [heightParity,height,halfBit]; decide
    · exact inside h
  have os:(∑ x∈O,x)=r:=by
    have e:=Finset.sum_sdiff (f:=id) ins
    change (∑ x∈O,x)+(∑ x∈insert 0 S,x)=∑ x∈F0,x at e
    rw [Finset.sum_insert z0,zero_add,rsum,fs] at e
    exact (add_eq_zero_iff_eq _ _).mp e
  have upper:O.card≤8:=(Finset.card_le_card sub).trans_eq e8
  change F0.card=8
  by_contra ne
  have options:O.card=6 ∨ O.card=8:=by omega
  rcases options with six|eight
  · let T:=A\O
    have c2:T.card=2:=by rw [Finset.card_sdiff_of_subset sub,e8,six]
    obtain ⟨a,b,ab,abset⟩:=Finset.card_eq_two.mp c2
    have ha:a∈A:=by apply Finset.sdiff_subset (s:=A) (t:=O); change a∈T; rw [abset]; simp
    have hb:b∈A:=by apply Finset.sdiff_subset (s:=A) (t:=O); change b∈T; rw [abset]; simp
    have sum:=Finset.sum_sdiff (f:=id) sub
    change (∑ x∈T,x)+(∑ x∈O,x)=∑ x∈A,x at sum
    rw [abset,Finset.sum_pair ab,os,az] at sum
    have ba:b=a+r:=by
      have e: a+b=r:=(add_eq_zero_iff_eq _ _).mp sum
      rw [←e,←add_assoc,(add_eq_zero_iff_eq _ _).mpr rfl,zero_add]
    have qa:D.qBase b=D.qBase a+1:=ba ▸ swap a ha
    let H:Word 6→Prop:=fun x=>D.qBase x=1
    have c1:(T.filter H).card=1:=by
      rw [abset]
      rcases Binary60.Low.bitCases (D.qBase a) with p|p
      · rw [p,zero_add] at qa
        rw [Finset.filter_insert,Finset.filter_singleton]; simp [H,p,qa]
      · rw [p] at qa
        have v:D.qBase b=0:=qa.trans (by decide)
        rw [Finset.filter_insert,Finset.filter_singleton]; simp [H,p,v]
    have p0:(D.qBase (0:Word 6))=0:=by simp [qBase,halfBit]
    have s3':(S.filter H).card=3:=by rw [Finset.filter_true_of_mem (fun x hx=>ns x hx),s3]
    have ee:((insert 0 S).filter H)=S.filter H:=by rw [Finset.filter_insert]; simp [H,p0]
    have u:=Finset.sdiff_union_of_subset sub
    have v:O ∪ insert 0 S=F0:=Finset.sdiff_union_of_subset ins
    have d1:Disjoint (T.filter H) (O.filter H):=
      (Finset.disjoint_sdiff.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have d2:Disjoint (O.filter H) ((insert 0 S).filter H):=
      (Finset.disjoint_sdiff.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have n1:=Finset.card_union_of_disjoint d1
    have n2:=Finset.card_union_of_disjoint d2
    rw [←Finset.filter_union,u,quad4,c1] at n1
    rw [←Finset.filter_union,v,ee,s3'] at n2
    have odd:=D.odd_ns_support hk ev br hr
    change (F0.filter H).card%2=1 at odd
    omega
  · have same:O=A:=Finset.eq_of_subset_of_card_le sub (by omega)
    rw [same,az] at os
    exact rn os.symm
end Binary57.Chart
