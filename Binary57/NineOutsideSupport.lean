import Binary57.NineMarkCap
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {C:BinaryCode 57} (D:Chart C 6 2)

noncomputable def outsideSupport := D.goodSupport \ insert 0 D.nsSites

theorem nine_outside_card (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (top:∀ x:C,wt x.val≤44) :
    D.outsideSupport.card+(nonsing C).card+1=D.goodSupport.card ∧
    D.outsideSupport.card≤2^(6-(nonsing C).card) := by
  let S:=D.nsSites
  let E:=insert (0:Word 6) S
  let O:=D.outsideSupport
  let F0:=D.goodSupport
  let n:=(nonsing C).card
  obtain ⟨sub,one,pair,aff⟩:=D.nsSites_structure hk hd ev hf hi br hr m top
  have n0:(0:Word 6)∉S:=by
    intro nz; have q:=one _ nz; simp [qBase,halfBit] at q
  have einside:E⊆F0:=by
    intro x mx
    rcases Finset.mem_insert.mp mx with rfl|b
    · change (0:Word 6)∈D.goodSupport
      unfold goodSupport
      apply Binary60.Low.mem_supp.mpr
      change heightParity (D.coords (0:Word 6×Word 2)).val≠0
      rw [map_zero]; norm_num [heightParity,height,halfBit]; decide
    · exact sub b
  have size:E.card=n+1:=by
    have h:=D.nsSites_card hi
    change S.card=n at h
    rw [show E=insert 0 S from rfl,Finset.card_insert_of_notMem n0,h]
  have disj:O.card+E.card=F0.card := Finset.card_sdiff_add_card_eq_card einside
  have total:O.card+n+1=F0.card:=by rw [size] at disj; omega
  refine ⟨total,?_⟩
  have k:D.nsSites.card=n:=D.nsSites_card hi
  let e:Fin n≃S:=(Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans k)).symm
  let z (i:Fin n):Word 6:=(e i).val
  have inj:Function.Injective z:=Subtype.val_injective.comp e.injective
  have gr (i j:Fin n):D.quotientPair (z i) (z j)=if i=j then 0 else 1:=by
    by_cases eq:i=j
    · subst j; rw [if_pos rfl]; exact Symplectic.alternating ev (D.word (z i) 0)
    · rw [if_neg eq]; exact pair _ (e i).property _ (e j).property (inj.ne eq)
  have all (x:Word 6) (mx:x∈O) (i:Fin n) : D.quotientPair (z i) x=1 := by
    have t:=Finset.mem_sdiff.mp mx
    exact aff x t.1 (fun q=>t.2 (Finset.mem_insert.mpr (Or.inl q))) (fun p=>t.2 (Finset.mem_insert_of_mem p)) _ (e i).property
  have lim:n≤6:=D.nine_mark_cap hk hd ev hf hi br hr m top
  have low:8≤F0.card:= (D.support_moments ev hr).1
  have pos : 0<O.card := by
    by_contra! h
    have e : O.card=0 := Nat.eq_zero_of_le_zero h
    rw [e,Nat.zero_add] at total
    have h1 : F0.card ≤ 7 := total.symm ▸ Nat.succ_le_succ lim
    exact (by decide : ¬ 8 ≤ 7) (low.trans h1)
  obtain ⟨x,mx⟩:=Finset.card_pos.mp pos
  have onto:=D.eval_points_onto_of_one z hr gr x (all x mx)
  let J:Finset (Word 6):=Finset.univ.filter (fun x=>D.evalPoints z x=(fun _=>1))
  have sJ:O⊆J := fun y hy=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,funext (all y hy)⟩
  exact (Finset.card_le_card sJ).trans_eq (D.eval_points_fibre z onto _)

theorem nine_support_eight_large (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (top:∀ x:C,wt x.val≤44) (many:4≤(nonsing C).card) :
    D.goodSupport.card=8 := by
  obtain ⟨sum,ineq⟩:=D.nine_outside_card hk hd ev hf hi br hr m top
  obtain ⟨base,par,_⟩:=D.support_moments ev hr
  have cap:=D.nine_mark_cap hk hd ev hf hi br hr m top
  interval_cases (nonsing C).card <;> norm_num at ineq <;> omega
end Binary57.Chart
