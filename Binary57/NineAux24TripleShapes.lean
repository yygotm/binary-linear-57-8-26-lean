import Binary57.NineAux24Triples

namespace Binary57.NineAux24
open Binary58 BinaryBasics CodeArithmetic Chart Isotropic WittCoordinates
open NineZero.PairsAxes
open scoped BigOperators Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 2580000

def tripleIndex (i:Fin 3):Plane:=![NineZero.PairsAxes.A,NineZero.PairsAxes.B,NineZero.PairsAxes.A+NineZero.PairsAxes.B] i

theorem triple_index_law : Function.Injective tripleIndex :=
  (by decide : ∀ i j:Fin 3,tripleIndex i=tripleIndex j→i=j)

theorem triple_index_image : Finset.univ.image tripleIndex=anisTriple :=by decide

theorem triple_index_sum : ∑ i:Fin 3,tripleIndex i=0:=by decide

structure PairOfTriples where
  first : Fin 3→Word 7
  second : Fin 3→Word 7
  firstInj : Function.Injective first
  secondInj : Function.Injective second
  disjoint : ∀ i j,first i≠second j
  firstSum : ∑ i,first i=0
  secondSum : ∑ i,second i=0

def PairOfTriples.words (U:PairOfTriples):Finset (Word 7):=
  Finset.univ.image U.first ∪ Finset.univ.image U.second

theorem PairOfTriples.words_card (U:PairOfTriples):U.words.card=6:=by
  unfold words
  rw [Finset.card_union_of_disjoint,Finset.card_image_of_injective _ U.firstInj,
    Finset.card_image_of_injective _ U.secondInj]
  · decide
  · rw [Finset.disjoint_left]
    intro w a b
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp a
    obtain ⟨j,_,e⟩:=Finset.mem_image.mp b
    exact U.disjoint i j e.symm

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 7}
  {L:Submodule F (Word 6)} (H:CheckModel T L)

include H in
theorem normalized_pair_of_triples (Q:L→F) (E:Axes≃ₗ[F] L) (q:∀ x,Q (E x)=quad x)
    (inc:∀ i:Fin 7,(∑ x:L,if Q x=1 then ((T.eval x.val i).val:ℤ) else 0)=
                if ∃ x:L,T.eval x.val i=1 then 4 else 0):
    ∃ U:PairOfTriples,
      (∀ x:L,Q x=1↔H.eval7 x∈U.words) ∧
      (∀ i,sevenInside H.wide (U.first i)∧sevenInside H.wide (U.second i)) ∧
      (∑ i:Fin 3,(wt (U.first i):ℤ))=(if H.wide then 12 else 14) ∧
      (∑ i:Fin 3,(wt (U.second i):ℤ))=(if H.wide then 12 else 14) :=by
  let a:Plane→ₗ[F] Word 7:=H.eval7.comp (E.toLinearMap.comp (LinearMap.inl F Plane Plane))
  let b:Plane→ₗ[F] Word 7:=H.eval7.comp (E.toLinearMap.comp (LinearMap.inr F Plane Plane))
  have aa:Function.Injective a:=fun _ _ e=>congrArg Prod.fst (E.injective (H.eval7_inj e))
  have bb:Function.Injective b:=fun _ _ e=>congrArg Prod.snd (E.injective (H.eval7_inj e))
  have ab (i j:Fin 3):a (tripleIndex i)≠b (tripleIndex j):=fun e=>by
    have z:(tripleIndex i,0)=((0:Plane),tripleIndex j):=E.injective (H.eval7_inj e)
    exact (by decide : ∀ i:Fin 3,tripleIndex i≠0) i (congrArg Prod.fst z)
  let U:PairOfTriples:=⟨a ∘ tripleIndex,b ∘ tripleIndex,aa.comp triple_index_law,bb.comp triple_index_law,
    ab,(map_sum a tripleIndex Finset.univ).symm.trans ((congrArg a triple_index_sum).trans a.map_zero),
    (map_sum b tripleIndex Finset.univ).symm.trans ((congrArg b triple_index_sum).trans b.map_zero)⟩
  have x1 (x:L):Q x=1↔H.eval7 x∈U.words:=by
    obtain ⟨p,rfl⟩:=E.surjective x
    rw [q]
    simp only [PairOfTriples.words,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
    change quad p=1↔(∃ i,H.eval7 (E (tripleIndex i,0))=H.eval7 (E p))∨
      (∃ i,H.eval7 (E (0,tripleIndex i))=H.eval7 (E p))
    simp only [H.eval7_inj.eq_iff,E.injective.eq_iff]
    exact (by decide +kernel : ∀ p:Axes,quad p=1↔(∃ i:Fin 3,(tripleIndex i,0)=p)∨
      (∃ i:Fin 3,(0,tripleIndex i)=p)) p
  have mem (x:L):sevenInside H.wide (H.eval7 x):=(H.eval7_mem _).mp ⟨x,rfl⟩
  have f:=H.triple_weights Q E q inc
  dsimp only at f
  have eq (u:Plane→Word 7):
      (∑ i:Fin 3,(wt (u (tripleIndex i)):ℤ))=∑ x∈anisTriple,(wt (u x):ℤ):=by
    rw [←triple_index_image,Finset.sum_image triple_index_law.injOn]
  refine ⟨U,x1,fun i=>⟨mem _,mem _⟩,?_,?_⟩
  · change (∑ i:Fin 3,(wt (a (tripleIndex i)):ℤ))=_
    exact (eq a).trans f.1
  · change (∑ i:Fin 3,(wt (b (tripleIndex i)):ℤ))=_
    exact (eq b).trans (f.2.trans f.1)

end Binary57.NineAux24
