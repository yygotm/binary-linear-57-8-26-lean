import Binary57.OddFifteenTriples
import Binary57.OddThirteenStar

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def edgeCode (star:Bool) (i:Fin 5):ℕ:=
  (if star then ![9,17,33,66,132] else ![9,17,10,18,132]) i

def sixWord (star:Bool) (i:Fin 5):Word 8:=bits8 (255 ^^^ edgeCode star i)

def graphA (star:Bool):Word 8:=if star then starA else commonA
def graphB (star:Bool):Word 8:=if star then starB else commonB

def numericPerm (star:Bool) (j:Fin 6):Equiv.Perm (Fin 5):=
  if star then
    (![Equiv.refl _,Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 1 2,
      (Equiv.swap 0 1).trans (Equiv.swap 1 2),(Equiv.swap 1 2).trans (Equiv.swap 0 1)] :
      Fin 6→Equiv.Perm (Fin 5)) j
  else
    (![Equiv.refl _,
      (Equiv.swap 0 2).trans (Equiv.swap 1 3),
      (Equiv.swap 0 1).trans (Equiv.swap 2 3),
      (Equiv.swap 0 3).trans (Equiv.swap 1 2),Equiv.refl _,Equiv.refl _] :
      Fin 6→Equiv.Perm (Fin 5)) j

def graphPerm (star:Bool) (j:Fin 6):Equiv.Perm (Fin 8):=
  if star then
    (![Equiv.refl _,Equiv.swap 3 4,Equiv.swap 3 5,Equiv.swap 4 5,
      (Equiv.swap 4 5).trans (Equiv.swap 3 4),(Equiv.swap 3 4).trans (Equiv.swap 4 5)] :
      Fin 6→Equiv.Perm (Fin 8)) j
  else
    (![Equiv.refl _,Equiv.swap 0 1,Equiv.swap 3 4,
      (Equiv.swap 0 1).trans (Equiv.swap 3 4),Equiv.refl _,Equiv.refl _] :
      Fin 6→Equiv.Perm (Fin 8)) j

def graphOmega (star:Bool):Finset (Word 8):=
  if star then tripleSet (sixWord true 1) (sixWord true 3) ∪ tripleSet (sixWord true 2) (sixWord true 4)
  else tripleSet (sixWord false 1) (sixWord false 2) ∪ tripleSet (sixWord false 4) (sixWord false 3)

theorem graph_sixes : ∀ (star:Bool) (x:Word 8),oddSpace (graphA star) (graphB star) x→wt x=6→
    ∃ i:Fin 5,sixWord star i=x:=by decide +kernel

theorem graph_six_inj (star:Bool):Function.Injective (sixWord star):=
  (by decide +kernel : ∀ star:Bool,∀ i j:Fin 5,sixWord star i=sixWord star j→i=j) star

theorem compare_edge_sum : ∀ (b:Bool) (i j:Fin 5),
    (wt (sixWord b i + sixWord b j)=4)↔(edgeCode b i &&& edgeCode b j)=0:=by decide +kernel

theorem edge_sum_ne : ∀ (b:Bool) (i j k l:Fin 5),
    sixWord b i+sixWord b j≠sixWord b k+sixWord b l →
    (edgeCode b i ^^^ edgeCode b j)≠(edgeCode b k ^^^ edgeCode b l):=by decide +kernel

theorem graph_perm_bits : ∀ (star:Bool) (p:Fin 6),
    Cost.permute (graphPerm star p) firstThree=firstThree ∧
    (∀ x,twoChecks (graphA star) (graphB star) x↔
      twoChecks (graphA star) (graphB star) (Cost.permute (graphPerm star p) x)) ∧
    ∀ i,Cost.permute (graphPerm star p) (sixWord star i)=sixWord star (numericPerm star p i):=by decide +kernel

def targetPairs (star:Bool) : Finset (Finset (Fin 5)):=
  if star then {{1,3},{2,4}} else {{1,2},{4,3}}

def disjointPairing (b:Bool) (s i j k l:Fin 5):Prop :=
  i≠j ∧ i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧ k≠l ∧
  i≠s ∧ j≠s ∧ k≠s ∧ l≠s ∧
  (edgeCode b i &&& edgeCode b j)=0 ∧ (edgeCode b k &&& edgeCode b l)=0 ∧
  (edgeCode b i ^^^ edgeCode b j)≠(edgeCode b k ^^^ edgeCode b l)
instance (b:Bool) (s i j k l:Fin 5):Decidable (disjointPairing b s i j k l):=by
  unfold disjointPairing
  infer_instance

def graphMatch (b:Bool) (p:Fin 6) (i j k l:Fin 5):Prop :=
  ({{numericPerm b p i,numericPerm b p j},{numericPerm b p k,numericPerm b p l}}:Finset (Finset (Fin 5)))=targetPairs b
instance (b:Bool) (p:Fin 6) (i j k l:Fin 5):Decidable (graphMatch b p i j k l):=by
  unfold graphMatch
  infer_instance

 
 
private theorem graph_pairs_false : ∀ s i j k l:Fin 5,disjointPairing false s i j k l→
    ∃ p:Fin 6,numericPerm false p s=0 ∧ graphMatch false p i j k l:=by decide +kernel
private theorem graph_pairs_true : ∀ s i j k l:Fin 5,disjointPairing true s i j k l→
    ∃ p:Fin 6,numericPerm true p s=0 ∧ graphMatch true p i j k l:=by decide +kernel

theorem graph_pairing (b:Bool) (s i j k l:Fin 5) (h:disjointPairing b s i j k l):
    ∃ p:Fin 6,numericPerm b p s=0∧ graphMatch b p i j k l:=by
  cases b
  · exact graph_pairs_false _ _ _ _ _ h
  · exact graph_pairs_true _ _ _ _ _ h

theorem graph_image {Ω:Finset (Word 8)} (X:PositiveFrame Ω) (b:Bool) (s:Word 8)
    (sp:oddSpace (graphA b) (graphB b) s) (sw:wt s=6) (ns:s∉Ω)
    (all:∀ x∈Ω,oddSpace (graphA b) (graphB b) x∧(wt x=4∨wt x=6))
    (count:∀ c:Bool,((Finset.univ:Finset (Fin 3)).filter (fun i=>wt (X.rows c i)=6)).card=2):
    ∃ p:Equiv.Perm (Fin 8),Cost.permute p firstThree=firstThree ∧
      (∀ x,twoChecks (graphA b) (graphB b) x↔twoChecks (graphA b) (graphB b) (Cost.permute p x)) ∧
      Cost.permute p s=sixWord b 0 ∧ Ω.image (Cost.permute p)=graphOmega b:=by
  obtain ⟨a,c,ac,wa,wc,e1,nw1⟩:=X.two_sixes false (count false)
  obtain ⟨d,e,de,wd,we,e2,nw2⟩:=X.two_sixes true (count true)
  let word (col:Bool) (i:Fin 3):Word 8:=X.rows col i
  obtain ⟨S,rfl⟩:=graph_sixes b s sp sw
  obtain ⟨i,ei⟩:=graph_sixes b (word false a) (all _ (X.row_mem false a)).1 wa
  obtain ⟨j,ej⟩:=graph_sixes b (word false c) (all _ (X.row_mem false c)).1 wc
  obtain ⟨k,ek⟩:=graph_sixes b (word true d) (all _ (X.row_mem true d)).1 wd
  obtain ⟨l,el⟩:=graph_sixes b (word true e) (all _ (X.row_mem true e)).1 we
  have ns1 (u:Fin 5) (c:Bool) (v:Fin 3) (eq:sixWord b u=X.rows c v):u≠S:=
    fun r=>ns ((congrArg (sixWord b) r).symm ▸ (eq.symm ▸ X.row_mem c v))
  have sum1:sixWord b i+sixWord b j ∈ Finset.univ.image (X.rows false):=by
    rw [e1,ei,ej,tripleSet]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have sum2:sixWord b k+sixWord b l ∈ Finset.univ.image (X.rows true):=by
    rw [e2,ek,el,tripleSet]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have W (u:Word 8) (col:Bool) (m:u∈Finset.univ.image (X.rows col)):u∈Ω:=by
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp m
    exact X.row_mem col v
  have h1:wt (sixWord b i+sixWord b j)=4:=(all _ (W _ false sum1)).2.resolve_right (by simpa only [ei,ej] using nw1)
  have h2:wt (sixWord b k+sixWord b l)=4:=(all _ (W _ true sum2)).2.resolve_right (by simpa only [ek,el] using nw2)
  obtain ⟨p,hp,hm⟩:=graph_pairing b S i j k l (by
    refine ⟨?_,?_,?_,?_,?_,?_,ns1 i false a ei,ns1 j false c ej,ns1 k true d ek,ns1 l true e el,
      (compare_edge_sum _ _ _).mp h1,(compare_edge_sum _ _ _).mp h2,edge_sum_ne _ _ _ _ _ ?_⟩
    · intro h
      exact ac (X.distinct false (ei.symm.trans ((congrArg (sixWord b) h).trans ej)))
    · exact fun h=>X.disjoint a d (ei.symm.trans ((congrArg (sixWord b) h).trans ek))
    · exact fun h=>X.disjoint a e (ei.symm.trans ((congrArg (sixWord b) h).trans el))
    · exact fun h=>X.disjoint c d (ej.symm.trans ((congrArg (sixWord b) h).trans ek))
    · exact fun h=>X.disjoint c e (ej.symm.trans ((congrArg (sixWord b) h).trans el))
    · intro h
      exact de (X.distinct true (ek.symm.trans ((congrArg (sixWord b) h).trans el)))
    · intro h
      obtain ⟨v,_,eqv⟩:=Finset.mem_image.mp sum1
      obtain ⟨w,_,eqw⟩:=Finset.mem_image.mp sum2
      exact X.disjoint v w (eqv.trans (h.trans eqw.symm)))
  obtain ⟨fp,tr,wp⟩:=graph_perm_bits b p
  let V:=Cost.permute (graphPerm b p)
  have im (u v:Fin 5):(tripleSet (sixWord b u) (sixWord b v)).image V=
      tripleSet (sixWord b (numericPerm b p u)) (sixWord b (numericPerm b p v)):=by
    unfold tripleSet
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,map_add,wp,wp]
  have pair_union (u v k l:Fin 5) (h:({{u,v},{k,l}}:Finset (Finset (Fin 5)))=targetPairs b):
      tripleSet (sixWord b u) (sixWord b v) ∪ tripleSet (sixWord b k) (sixWord b l)=graphOmega b:=by
    let f (P:Finset (Fin 5)):= (P.image (sixWord b)) ∪ ((P.powersetCard 2).image (fun S=>∑ x∈S,sixWord b x))
    have th (i j:Fin 5) (ne:i≠j):f {i,j}=tripleSet (sixWord b i) (sixWord b j):=by
      have e:({i,j}:Finset (Fin 5)).powersetCard 2={{i,j}}:=by
        nth_rw 1 [←Finset.card_pair ne]
        apply Finset.powersetCard_self
      simp only [f,e,Finset.image_singleton,Finset.image_insert,Finset.sum_pair ne,tripleSet]
      ext x
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      tauto
    have nei (i j k l:Fin 5) : ∀ b:Bool,
        ({{i,j},{k,l}}:Finset (Finset (Fin 5)))=targetPairs b→i≠j∧k≠l:=by
      exact (by decide +kernel : ∀ i j k l:Fin 5,∀ b:Bool,
        ({{i,j},{k,l}}:Finset (Finset (Fin 5)))=targetPairs b→i≠j∧k≠l) i j k l
    obtain ⟨n1,n2⟩:=nei u v k l b h
    rw [←th u v n1,←th k l n2]
    have z:=congrArg (fun G:Finset (Finset (Fin 5))=>G.biUnion f) h
    rw [Finset.biUnion_insert,Finset.singleton_biUnion] at z
    rw [z]
    cases b
    · change ({{1,2},{4,3}}:Finset (Finset (Fin 5))).biUnion f=_
      rw [Finset.biUnion_insert,Finset.singleton_biUnion,th 1 2 (by decide),th 4 3 (by decide)]
      rfl
    · change ({{1,3},{2,4}}:Finset (Finset (Fin 5))).biUnion f=_
      rw [Finset.biUnion_insert,Finset.singleton_biUnion,th 1 3 (by decide),th 2 4 (by decide)]
      rfl
  refine ⟨graphPerm b p,fp,tr, (wp S).trans (congrArg (sixWord b) hp),?_⟩
  change sixWord b i=X.rows false a at ei
  change sixWord b j=X.rows false c at ej
  change sixWord b k=X.rows true d at ek
  change sixWord b l=X.rows true e at el
  conv_lhs => rw [X.images,e1,e2,←ei,←ej,←ek,←el,Finset.image_union]
  rw [im,im]
  exact pair_union _ _ _ _ hm

end Binary57.EightOdd
