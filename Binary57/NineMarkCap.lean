import Binary57.NineEvalRank
import Binary57.MarkedAt
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem pairwise_one_rank {n:ℕ} (z:Fin n→Word 6)
    (gram:∀ i j,D.quotientPair (z i) (z j)=if i=j then 0 else 1) :
    n≤7 ∧ (n=7→∑ i,z i=0) := by
  let T:=combinePoints z
  have ker:T.ker≤Submodule.span F {(fun _=>1 : Word n)}:=by
    intro a ha
    have rel:=D.pairwise_one_relation z gram a (show T a=0 from ha)
    apply Submodule.mem_span_singleton.mpr
    refine ⟨∑ i,a i,?_⟩
    funext i
    change (∑ i,a i)*1=a i; rw [mul_one,←rel i]
  have dim1 : Module.finrank F T.ker≤Module.finrank F (Submodule.span F {(fun _=>1:Word n)}):=Submodule.finrank_mono ker
  have span : Module.finrank F (Submodule.span F {(fun _=>1:Word n)})≤1:=by
    classical
    by_cases z:(fun _=>1:Word n)=0
    · rw [z,Submodule.span_zero_singleton,finrank_bot]; decide
    · rw [finrank_span_singleton z]
  have d:=T.finrank_range_add_finrank_ker
  change Module.finrank F T.range+Module.finrank F T.ker=Module.finrank F (Word n) at d
  rw [Module.finrank_fin_fun] at d
  have r:=Submodule.finrank_le T.range
  rw [Module.finrank_fin_fun] at r
  refine ⟨by omega,fun m=>?_⟩
  have k:Module.finrank F T.ker=1:=by omega
  have p:Module.finrank F (Submodule.span F {(fun _=>1:Word n)})=1:=by
    apply Nat.le_antisymm span
    rw [←k]; exact dim1
  have eq:T.ker=Submodule.span F {(fun _=>1:Word n)}:=
    Submodule.eq_of_le_of_finrank_eq ker (k.trans p.symm)
  have mem : (fun _=>1:Word n)∈T.ker:=by rw [eq]; exact Submodule.mem_span_singleton_self _
  have z0 : T (fun _=>1)=0:=mem
  rw [combine_eq] at z0; simpa only [one_smul] using z0

theorem nine_mark_cap (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (top:∀ x:C,wt x.val≤44) : (nonsing C).card≤6 := by
  let S:=D.nsSites
  let U:Finset (Word 6):=(D.group 0).image D.frequency
  have img:S⊆U := by
    intro z hz; obtain ⟨i,mi,rfl⟩:=Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨i,marked_group D hr ▸ (Finset.mem_filter.mp mi).1,rfl⟩
  have mark (i:Fin 57) (hi:i∈D.group 0):marked C i:=
    (Finset.mem_filter.mp (marked_group D hr ▸ hi : i∈selected C)).2
  have iu:Set.InjOn D.frequency (D.group 0:Set (Fin 57)):=
    fun i mi j mj h=>D.frequency_inj hi i j (mark i mi) (mark j mj) h
  have cardU:U.card=9:=(Finset.card_image_of_injOn iu).trans m
  let e:=Fintype.equivFin S
  let z (i:Fin (Fintype.card S)):Word 6:=(e.symm i).val
  have zi:Function.Injective z:=Subtype.val_injective.comp e.symm.injective
  have facts:=D.nsSites_structure hk hd ev hf hi br hr m top
  have gram (i j:Fin (Fintype.card S)):D.quotientPair (z i) (z j)=if i=j then 0 else 1 := by
    by_cases eq:i=j
    · subst j; exact (Symplectic.alternating ev (D.word (z i) 0)).trans (if_pos rfl).symm
    · rw [if_neg eq]; exact facts.2.2.1 _ (e.symm i).property _ (e.symm j).property (zi.ne eq)
  have num:Fintype.card S=(nonsing C).card:=(Fintype.card_coe S).trans (D.nsSites_card hi)
  obtain ⟨u,v⟩:=D.pairwise_one_rank z gram
  by_contra! large
  have seven:Fintype.card S=7:=by omega
  have sz:=v seven
  have ss : (∑ x∈S,x)=0:=by
    have h:=Equiv.sum_comp e.symm (fun y:S=>y.val)
    exact (Finset.sum_coe_sort S id).symm.trans (h.symm.trans sz)
  have s0: D.markSum=0:=(D.two_force_even hk hd ev hf hi top (by omega) hr (Or.inr m) (by omega)).1
  have su:(∑ x∈U,x)=0:=by
    rw [Finset.sum_image iu]; exact s0
  let O:=U\S
  have o2:O.card=2:=by
    rw [Finset.card_sdiff_of_subset img,cardU]
    rw [Fintype.card_coe] at seven; omega
  have d:=Finset.sum_sdiff (f:=id) img
  change (∑ x∈O,x)+(∑ x∈S,x)=∑ x∈U,x at d
  rw [ss,su,add_zero] at d
  obtain ⟨a,b,ne,f⟩:=Finset.card_eq_two.mp o2
  rw [f,Finset.sum_pair ne] at d
  exact ne ((add_eq_zero_iff_eq _ _).mp d)
end Binary57.Chart
