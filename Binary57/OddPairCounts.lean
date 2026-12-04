import Binary57.OddLabelParity
import Binary57.OddAuxFrameTwos

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2450000

def edge8 (i j:Fin 8):Word 8:=unit 8 i+unit 8 j

def blockLabel (a b:Word 8) (i:Fin 8):Bool×Fin 4:=(decide (i.val<3),label a b i)

def twoWords (a b:Word 8):Finset (Word 8):=
  Finset.univ.filter (fun y=>oddSpace a b y∧wt y=2)

theorem edge_single (x:Word 8) (h:wt x=2):
    ∃ i j:Fin 8,i≠j∧x=edge8 i j:=
  (by decide +kernel : ∀ x:Word 8,wt x=2→∃ i j:Fin 8,i≠j∧x=edge8 i j) x h

private theorem pair_dot (a:Word 8) (i j:Fin 8):dot a (edge8 i j)=a i+a j:=by
  have h (k:Fin 8):dot a (unit 8 k)=a k:=by
    have w(l:Fin 8):a l*unit 8 k l=if l=k then a k else 0:=by
      by_cases h:l=k <;> simp [unit,h]
    unfold dot
    simp only [w,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [edge8,dot_add_right,h,h]

theorem edge_iff (a b:Word 8) (i j:Fin 8) (ne:i≠j):
    edge8 i j∈twoWords a b↔blockLabel a b i=blockLabel a b j:=by
  have w:wt (edge8 i j)=2:=
    (by decide +kernel : ∀ i j:Fin 8,i≠j→wt (edge8 i j)=2) i j ne
  rw [twoWords,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,w,and_true]
  change (dot firstThree (edge8 i j)=0 ∧ dot fullEight (edge8 i j)=0 ∧
    dot a (edge8 i j)=0 ∧ dot b (edge8 i j)=0)↔_
  rw [pair_dot,pair_dot,pair_dot,pair_dot]
  have p:fullEight i+fullEight j=0:=(by decide : ∀ i j:Fin 8,fullEight i+fullEight j=0) i j
  simp only [p,true_and,blockLabel,Prod.mk.injEq]
  have e:firstThree i+firstThree j=0↔decide (i.val<3)=decide (j.val<3):=
    (by decide : ∀ i j:Fin 8,firstThree i+firstThree j=0↔decide (i.val<3)=decide (j.val<3)) i j
  refine and_congr e ?_
  rw [←Fin.val_inj]
  exact (by decide : ∀ a b c d:F,(a+c=0∧b+d=0)↔a.val+2*b.val=c.val+2*d.val) _ _ _ _

private noncomputable def pairSets (a b:Word 8):Finset (Finset (Fin 8)):=
  Finset.univ.biUnion (fun c:Bool×Fin 4=>
    (Finset.univ.filter (fun i=>blockLabel a b i=c)).powersetCard 2)

private def bitSet (S:Finset (Fin 8)):Word 8:=fun i=>if i∈S then 1 else 0

private theorem bitSet_inj:Function.Injective bitSet:=by
  intro a b w
  ext i
  have e:=congrFun w i
  change (if i∈a then (1:F) else 0)=(if i∈b then 1 else 0) at e
  by_cases h:i∈a <;> by_cases k:i∈b <;> simp_all only [h,k,ite_true,ite_false,one_ne_zero,zero_ne_one]

private theorem bitSet_pair (i j:Fin 8) (ne:i≠j):bitSet {i,j}=edge8 i j:=
  (by decide +kernel : ∀ i j:Fin 8,i≠j→bitSet {i,j}=edge8 i j) i j ne

private theorem pairSets_image (a b:Word 8):
    (pairSets a b).image bitSet=twoWords a b:=by
  ext x
  constructor
  · intro m
    obtain ⟨S,sm,rfl⟩:=Finset.mem_image.mp m
    obtain ⟨c,_,sc⟩:=Finset.mem_biUnion.mp sm
    obtain ⟨sub,card⟩:=Finset.mem_powersetCard.mp sc
    obtain ⟨i,j,ne,rfl⟩:=Finset.card_eq_two.mp card
    rw [bitSet_pair i j ne]
    have p:blockLabel a b i=c:=(Finset.mem_filter.mp (sub (Finset.mem_insert_self _ _))).2
    have q:blockLabel a b j=c:=(Finset.mem_filter.mp (sub (by simp))).2
    exact (edge_iff a b i j ne).mpr (p.trans q.symm)
  · intro m
    obtain ⟨i,j,ne,rfl⟩:=edge_single x (Finset.mem_filter.mp m).2.2
    have e: blockLabel a b i=blockLabel a b j:=(edge_iff a b i j ne).mp m
    refine Finset.mem_image.mpr ⟨{i,j},Finset.mem_biUnion.mpr ⟨blockLabel a b i,Finset.mem_univ _,?_⟩,bitSet_pair i j ne⟩
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,Finset.card_pair ne⟩
    intro k h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.elim (fun t=>t ▸ rfl) (fun t=>t ▸ e.symm)⟩

theorem two_words_card (a b:Word 8):
    (twoWords a b).card=ChooseTwos (shortCounts a b)+ChooseTwos (longCounts a b):=by
  rw [←pairSets_image,Finset.card_image_of_injective _ bitSet_inj]
  unfold pairSets
  have dis (c d:Bool×Fin 4) (cd:c≠d):
      Disjoint ((Finset.univ.filter (fun i=>blockLabel a b i=c)).powersetCard 2)
        ((Finset.univ.filter (fun i=>blockLabel a b i=d)).powersetCard 2):=by
    rw [Finset.disjoint_left]
    intro S sc sd
    obtain ⟨c1,cc⟩:=Finset.mem_powersetCard.mp sc
    obtain ⟨d1,_⟩:=Finset.mem_powersetCard.mp sd
    obtain ⟨i,hi⟩:S.Nonempty:=Finset.card_pos.mp (by omega)
    exact cd (((Finset.mem_filter.mp (c1 hi)).2.symm).trans (Finset.mem_filter.mp (d1 hi)).2)
  rw [Finset.card_biUnion (fun c _ d _ h=>dis c d h),Fintype.sum_prod_type,Fintype.sum_bool]
  have count (j:Fin 4):
      ((Finset.univ:Finset (Fin 8)).filter (fun i=>blockLabel a b i=(true,j))).card=shortCounts a b j ∧
      ((Finset.univ:Finset (Fin 8)).filter (fun i=>blockLabel a b i=(false,j))).card=longCounts a b j:=by
    let e : Fin 3 ⊕ Fin 5 ≃ Fin 8 := finSumFinEquiv
    simp only [Finset.card_filter,←Equiv.sum_comp e,Fintype.sum_sum_type]
    have S (i:Fin 3):blockLabel a b (e (Sum.inl i))=(true,label a b (shortIndex i)):=by
      fin_cases i <;> rfl
    have B (i:Fin 5):blockLabel a b (e (Sum.inr i))=(false,label a b (longIndex i)):=by
      fin_cases i <;> rfl
    simp only [S,B,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,false_and,true_and,ite_false,
      Finset.sum_const_zero,zero_add,add_zero,shortCounts,longCounts,Finset.card_filter]
  simp only [Finset.card_powersetCard,Nat.choose_two_right,(fun j=>(count j).1),(fun j=>(count j).2),ChooseTwos]

end Binary57.EightOdd
