import Binary57.NineAux24Wide

namespace Binary57.NineAux24
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2650000

def PairOfTriples.exchange (U:PairOfTriples):PairOfTriples where
  first:=U.second
  second:=U.first
  firstInj:=U.secondInj
  secondInj:=U.firstInj
  disjoint i j:=(U.disjoint j i).symm
  firstSum:=U.secondSum
  secondSum:=U.firstSum

theorem exchange_words (U:PairOfTriples):U.exchange.words=U.words:=by
  exact Finset.union_comm _ _

private theorem mem_ordered (f:Fin 3→Word 7) (p:Equiv.Perm (Fin 3)) :
    Finset.univ.image f={f (p 0),f (p 1),f (p 2)}:=by
  ext x
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩:=p.surjective j
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (e|e|e)
    · exact ⟨p 0,e.symm⟩
    · exact ⟨p 1,e.symm⟩
    · exact ⟨p 2,e.symm⟩

private theorem sum_ordered (f:Fin 3→Word 7) (p:Equiv.Perm (Fin 3)) (h:∑ i,f i=0):
    f (p 0)+f (p 1)+f (p 2)=0:=by
  have e := Equiv.sum_comp p f
  rw [h,Fin.sum_univ_three] at e
  exact e

private theorem no_two (f:Fin 3→Word 7) (p:Equiv.Perm (Fin 3)) (i:Fin 3)
    (h:wt (f i)=2) (n0:wt (f (p 0))≠2) (n1:wt (f (p 1))≠2) (n2:wt (f (p 2))≠2):False:=by
  obtain ⟨j,rfl⟩:=p.surjective i
  fin_cases j
  · exact n0 h
  · exact n1 h
  · exact n2 h

private theorem same_two_sides (s a b:Word 7) (h:s+a+b=0):a+b=s:=by
  rw [add_assoc] at h
  exact ((add_eq_zero_iff_eq _ _).mp h).symm

theorem canonical_triples (wide:Bool) (U:PairOfTriples) (s:Word 7)
    (sm:s∈Finset.univ.image U.first)
    (hw:wt s=2)
    (mem:∀ x∈U.words,sevenInside wide x)
    (nz:∀ x∈U.words,x≠0)
    (two:∀ x∈U.words,wt x=2→x=s)
    (sum1:(∑ i:Fin 3,(wt (U.first i):ℤ))=(if wide then 12 else 14))
    (sum2:(∑ i:Fin 3,(wt (U.second i):ℤ))=(if wide then 12 else 14)):
    ∃ p:Equiv.Perm (Fin 7),
      (∀ x,sevenInside wide (Binary57.Cost.permute p x)↔sevenInside wide x) ∧
      Binary57.Cost.permute p s=(if wide then markedWide else markedNarrow) ∧
      U.words.image (Binary57.Cost.permute p)=(if wide then selectedWide else selectedNarrow):=by
  have ml (i:Fin 3):U.first i∈U.words:=Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have mr (i:Fin 3):U.second i∈U.words:=Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  obtain ⟨j,_,sj⟩:=Finset.mem_image.mp sm
  have two1 (i:Fin 3) (e:wt (U.first i)=2):U.first i=s:=two _ (ml i) e
  have two2 (i:Fin 3):wt (U.second i)≠2:=fun e=>U.disjoint j i (sj.trans (two _ (mr i) e).symm)
  have w1 (i:Fin 3):wt (U.first i)=2∨wt (U.first i)=4∨wt (U.first i)=6:=
    even_block_word_weights wide _ (mem _ (ml i)) (nz _ (ml i))
  have w2 (i:Fin 3):wt (U.second i)=2∨wt (U.second i)=4∨wt (U.second i)=6:=
    even_block_word_weights wide _ (mem _ (mr i)) (nz _ (mr i))
  cases wide
  · change (∑ i:Fin 3,(wt (U.first i):ℤ))=14 at sum1
    change (∑ i:Fin 3,(wt (U.second i):ℤ))=14 at sum2
    rcases (narrow_triple_weights U.first w1 sum1).resolve_right (fun ⟨p,a,b,c⟩=>
      no_two U.first p j (sj.symm ▸ hw) (by omega) (by omega) (by omega)) with ⟨p,a,b,c⟩
    rcases (narrow_triple_weights U.second w2 sum2).resolve_left (fun ⟨q,_,_,c⟩=>two2 (q 2) c) with ⟨q,d,e,f⟩
    have atS:=two1 (p 2) c
    have l : U.first (p 0)+U.first (p 1)=s:=by
      have h:=sum_ordered U.first p U.firstSum
      rw [atS] at h
      exact (add_eq_zero_iff_eq _ _).mp h
    have r : U.second (q 1)+U.second (q 2)=U.second (q 0):=
      same_two_sides _ _ _ (by exact sum_ordered U.second q U.secondSum)
    obtain ⟨g,inv,sp,op⟩:=normal_narrow s (U.first (p 0)) (U.first (p 1)) (U.second (q 0))
      (U.second (q 1)) (U.second (q 2)) l r
      (fun h=>(by decide : (0:Fin 3)≠1) (p.injective (U.firstInj h))) (U.disjoint _ _) (U.disjoint _ _)
      (mem _ (ml _)) (mem _ (ml _)) (mem _ (mr _)) (mem _ (mr _)) e f a b d
    refine ⟨g,inv,sp,?_⟩
    have set:U.words=({s,U.first (p 0),U.first (p 1),U.second (q 0),U.second (q 1),U.second (q 2)}:Finset (Word 7)):=by
      unfold PairOfTriples.words
      rw [mem_ordered U.first p,mem_ordered U.second q,atS]
      ext x
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      tauto
    rw [set]
    exact op
  · change (∑ i:Fin 3,(wt (U.first i):ℤ))=12 at sum1
    change (∑ i:Fin 3,(wt (U.second i):ℤ))=12 at sum2
    have f2 (i j:Fin 3) (i2:wt (U.first i)=2) (j2:wt (U.first j)=2):i=j:=
      U.firstInj ((two1 i i2).trans (two1 j j2).symm)
    have g2 (i j:Fin 3) (i2:wt (U.second i)=2) (_:wt (U.second j)=2):i=j:=(two2 i i2).elim
    rcases (wide_triple_weights U.first w1 sum1 f2).resolve_right (fun u=>by have x:=u j; rw [sj,hw] at x; omega) with ⟨p,a,b,c⟩
    have four:∀ i,wt (U.second i)=4:=
      (wide_triple_weights U.second w2 sum2 g2).resolve_left (fun ⟨q,_,e,_⟩=>two2 (q 1) e)
    have atS:=two1 (p 1) b
    have w:U.first (p 0)=effective7:=
      (by decide +kernel : ∀ x:Word 7,sevenInside true x→wt x=6→x=effective7) _ (mem _ (ml _)) a
    have l:U.first (p 0)+s=U.first (p 2):=by
      apply (add_eq_zero_iff_eq _ _).mp
      rw [←atS]; exact sum_ordered U.first p U.firstSum
    have r:U.second 0+U.second 1+U.second 2=0:=by
      have e:=U.secondSum
      rwa [Fin.sum_univ_three] at e
    obtain ⟨g,inv,sp,op⟩:=normal_wide s (U.first (p 0)) (U.first (p 2)) (U.second 0) (U.second 1)
      (U.second 2) hw w l r (mem _ (mr _)) (mem _ (mr _)) (mem _ (mr _)) (mem s (Finset.mem_union_left _ sm))
      (four 0) (four 1) (four 2)
      (fun e=>(by decide:(0:Fin 3)≠1) (U.secondInj e))
      (fun e=>(by decide:(0:Fin 3)≠2) (U.secondInj e))
      (fun e=>(by decide:(1:Fin 3)≠2) (U.secondInj e))
      (U.disjoint _ _) (U.disjoint _ _) (U.disjoint _ _)
    refine ⟨g,inv,sp,?_⟩
    have set:U.words=({s,U.first (p 0),U.first (p 2),U.second 0,U.second 1,U.second 2}:Finset (Word 7)):=by
      unfold PairOfTriples.words
      rw [mem_ordered U.first p,mem_ordered U.second (Equiv.refl _),atS]
      ext x
      simp only [Equiv.refl_apply,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      tauto
    rw [set]
    exact op

end Binary57.NineAux24
