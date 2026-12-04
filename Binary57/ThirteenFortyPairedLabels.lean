import Binary57.ThirteenFortyTripleLabel
import Binary57.ThirteenFortyModel2Verified
import Binary57.ThirteenFortyModel3Verified
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks LocalPrices FortyChart PairNormal
open LocalPrices.EvenAux
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

def markedPair2 (i:Fin 3):Word 6:=![pt 2,pt 24,pt 32] i

theorem pair_rows_two:pairRows 2={pt 2,pt 24,pt 32} := by decide +kernel

theorem pair2_iso (x:Word 6) (is:x∈modelLayer 2):
    blockEmbed x 0=blockEmbed x 3 :=
  (by decide +kernel : ∀ x∈modelLayer 2,blockEmbed x 0=blockEmbed x 3) x is

theorem pairs_no_zero (i:Fin 3):blockEmbed (markedPair2 i) 0=0 ∧ blockEmbed (markedPair2 i) 3=0:=
  (by decide : ∀ i:Fin 3,blockEmbed (markedPair2 i) 0=0 ∧ blockEmbed (markedPair2 i) 3=0) i

theorem quartet_zero {x:Word 6} (hx:x∈modelLayer 2) (h:modelWeight x=4)
    (z:blockEmbed x 0=1) : x=pt 13 ∨ x=pt 15 ∨ x=pt 21 ∨ x=pt 23 :=
  (by decide +kernel : ∀ x∈modelLayer 2,modelWeight x=4→blockEmbed x 0=1→
    x=pt 13 ∨ x=pt 15 ∨ x=pt 21 ∨ x=pt 23) x hx h z

def pairedRow (i:Fin 2):Word 6:=if i=0 then pt 2 else pt 24
def otherRow (i:Fin 2):Word 6:=if i=0 then pt 24 else pt 2

def posTwo (i:Fin 2) (x:Word 6):Finset (Word 6) :=
    triangle (otherRow i) (pt 32) ∪ triangle (pairedRow i) x

 

theorem paired_triangles_two (O:Finset (Word 6))
    (low:pairRows 2⊆O) (a b c d:Word 6)
    (sep:Disjoint (triangle a b) (triangle c d)) (sA:(triangle a b).card=3) (sB:(triangle c d).card=3)
    (eq:O=triangle a b∪triangle c d) :
    ∃ (i j k:Fin 3) (V:Finset (Word 6)), (i≠j ∧ j≠k ∧ i≠k) ∧
      Disjoint (triangle (markedPair2 i) (markedPair2 j)) V ∧ V.card=3 ∧
      (∃ u v:Word 6,V=triangle u v) ∧ markedPair2 k∈V ∧
      O=triangle (markedPair2 i) (markedPair2 j)∪V := by
  let A:=triangle a b
  let B:=triangle c d
  have marksIn (t:Fin 3):markedPair2 t∈O:=by
    apply low
    rw [pair_rows_two]
    fin_cases t <;> decide
  have inc (t:Fin 3):markedPair2 t∈A∪B:=eq ▸ marksIn t
  have diff : Function.Injective markedPair2:=by decide
  have non (i j k:Fin 3) (ds:i≠j ∧ j≠k ∧ i≠k):
      markedPair2 k∉triangle (markedPair2 i) (markedPair2 j):=
    (by decide +kernel : ∀ i j k:Fin 3,(i≠j ∧ j≠k ∧ i≠k)→
      markedPair2 k∉triangle (markedPair2 i) (markedPair2 j)) i j k ds
  have tr (i j k:Fin 3) (ds:i≠j ∧ j≠k ∧ i≠k)
      (u v w z:Word 6)
      (mU:(triangle u v).card=3) (mV:(triangle w z).card=3)
      (sep':Disjoint (triangle u v) (triangle w z))
      (eq':O=triangle u v∪triangle w z)
      (ai:markedPair2 i∈triangle u v) (bi:markedPair2 j∈triangle u v):
      ∃ V:Finset (Word 6),Disjoint (triangle (markedPair2 i) (markedPair2 j)) V ∧
        V.card=3 ∧ (∃ u v:Word 6,V=triangle u v) ∧ markedPair2 k∈V ∧
        O=triangle (markedPair2 i) (markedPair2 j)∪V := by
    have H:=two_of_triangle mU _ _ ai bi (fun h=>ds.1 (diff h))
    have K:markedPair2 k∈O:=marksIn k
    rw [H] at sep' eq'
    refine ⟨triangle w z,sep',mV,⟨w,z,rfl⟩,?_,eq'⟩
    rw [eq'] at K
    exact (Finset.mem_union.mp K).resolve_left (non i j k ds)
  rcases three_to_one A B (markedPair2 0) (markedPair2 1) (markedPair2 2) (inc 0) (inc 1) (inc 2) with h|h|h|h|h|h
  · obtain ⟨V,hV⟩:=tr 0 1 2 (by decide) a b c d sA sB sep eq h.1 h.2
    exact ⟨0,1,2,V,by decide,hV⟩
  · obtain ⟨V,hV⟩:=tr 0 2 1 (by decide) a b c d sA sB sep eq h.1 h.2
    exact ⟨0,2,1,V,by decide,hV⟩
  · obtain ⟨V,hV⟩:=tr 1 2 0 (by decide) a b c d sA sB sep eq h.1 h.2
    exact ⟨1,2,0,V,by decide,hV⟩
  · obtain ⟨V,hV⟩:=tr 0 1 2 (by decide) c d a b sB sA sep.symm (eq.trans (Finset.union_comm _ _)) h.1 h.2
    exact ⟨0,1,2,V,by decide,hV⟩
  · obtain ⟨V,hV⟩:=tr 0 2 1 (by decide) c d a b sB sA sep.symm (eq.trans (Finset.union_comm _ _)) h.1 h.2
    exact ⟨0,2,1,V,by decide,hV⟩
  · obtain ⟨V,hV⟩:=tr 1 2 0 (by decide) c d a b sB sA sep.symm (eq.trans (Finset.union_comm _ _)) h.1 h.2
    exact ⟨1,2,0,V,by decide,hV⟩

variable {C:BinaryCode 57} {D:Chart C 6 2} (H:FortyChart D)

theorem positive_row_two (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=13)
    (s:D.markSum=0) (w:mass (D.auxG 6)=40) (kind:H.m=2):
    ∃ (i:Fin 2) (x:Word 6),(x=pt 13 ∨ x=pt 15 ∨ x=pt 21 ∨ x=pt 23) ∧ H.positive=posTwo i x := by
  obtain ⟨a,b,c,d,sep,nA,nB,eq⟩:=H.positive_triangles
  have inc:pairRows 2⊆H.positive:=by rw [←kind]; exact H.positive_contains_twos
  obtain ⟨i,j,k,V,hij,sepV,v3,⟨u,v,eV⟩,kV,eO⟩:=paired_triangles_two H.positive inc a b c d sep nA nB eq
  let t:=markedPair2 k
  let U:=triangle (markedPair2 i) (markedPair2 j)
  have layer (x:Word 6) (hx:x∈H.positive):x∈modelLayer 2:=by
    obtain ⟨p,e,_⟩:=(H.in_positive x).mp hx
    have r:=(H.checks x).mp (e ▸ p.property)
    rw [kind] at r
    simp only [modelLayer,Finset.mem_filter,Finset.mem_univ,true_and,inModel,decide_eq_true_eq]
    exact r
  have zv (b:Fin 8) (b0:b=0 ∨ b=3): (∑ x∈U,((blockEmbed x b).val:ℤ))=0:=by
    apply Finset.sum_eq_zero
    intro p hp
    have z (i:Fin 3):blockEmbed (markedPair2 i) b=0:=b0.elim (fun e=>e.symm ▸ (pairs_no_zero i).1) (fun e=>e.symm ▸ (pairs_no_zero i).2)
    change p∈triangle (markedPair2 i) (markedPair2 j) at hp
    rcases in_triangle.mp hp with rfl|rfl|rfl
    · rw [z,ZMod.val_zero,Nat.cast_zero]
    · rw [z,ZMod.val_zero,Nat.cast_zero]
    · rw [map_add,Pi.add_apply,z,z,add_zero,ZMod.val_zero,Nat.cast_zero]
  obtain ⟨e,he⟩:=H.positive_bit_count hk ev hf br hr m s w
  have two:(∑ x∈H.positive,((blockEmbed x 0).val:ℤ))=2 := by
    by_cases p:(0:Fin 8)=e
    · have E:=he 3
      dsimp only at E
      have q:(3:Fin 8)≠e:=fun q=>by rw [←p] at q; exact (by decide : (3:Fin 8)≠0) q
      rw [if_neg q] at E
      calc
        _=(∑ x∈H.positive,((blockEmbed x 3).val:ℤ)):=Finset.sum_congr rfl
          (fun x hx=>congrArg (fun z:F=>(z.val:ℤ)) (pair2_iso x (layer x hx)))
        _=2:=E
    · have r:=he 0
      dsimp only at r
      rw [if_neg p] at r
      exact r
  have v2:(∑ x∈V,((blockEmbed x 0).val:ℤ))=2:=by
    change H.positive=U∪V at eO
    rw [eO,Finset.sum_union sepV,zv 0 (Or.inl rfl),zero_add] at two
    exact two
  obtain ⟨x,xv,x1⟩:∃ x∈V,blockEmbed x 0=1:=by
    by_contra! h
    have o:(∑ x∈V,((blockEmbed x 0).val:ℤ))=0:=by
      apply Finset.sum_eq_zero
      intro x hx
      rw [(Binary60.Low.bitCases _).resolve_right (h x hx),ZMod.val_zero,Nat.cast_zero]
    omega
  have tx:t≠x:=by
    intro e
    have h: blockEmbed t 0=0:=(pairs_no_zero k).1
    rw [e,x1] at h
    exact one_ne_zero h
  have vf:V=triangle t x:=by
    rw [eV] at v3 kV xv ⊢
    exact two_of_triangle v3 t x kV xv tx
  have incV (z:Word 6) (zv:z∈V):z∈H.positive:=eO.symm ▸ Finset.mem_union_right _ zv
  have ht (l:Fin 3):blockEmbed (markedPair2 l) 0=0:=(pairs_no_zero l).1
  have w4 (p:Word 6) (pv:p∈V) (p1:blockEmbed p 0=1):modelWeight p=4:=by
    have r:=(H.positive_admissible hk ev hf br hr m s w).2 p (incV p pv)
    apply r.resolve_left
    intro w
    have L:p∈pairRows 2:=Finset.mem_filter.mpr ⟨layer p (incV p pv),w⟩
    have z:blockEmbed p 0=0:=
      (by decide +kernel : ∀ z∈pairRows 2,blockEmbed z 0=0) p L
    exact one_ne_zero (p1.symm.trans z)
  have t1:blockEmbed (t+x) 0=1:=by rw [map_add,Pi.add_apply,ht k,zero_add,x1]
  have tv:t+x∈V:=by rw [vf]; simp [in_triangle]
  have xOpts:=quartet_zero (layer x (incV x xv)) (w4 x xv x1) x1
  have tOpts:=quartet_zero (layer (t+x) (incV (t+x) tv)) (w4 (t+x) tv t1) t1
  have only:k≠2:=by
    intro k2
    have h:∀ x:Word 6,(x=pt 13 ∨ x=pt 15 ∨ x=pt 21 ∨ x=pt 23)→
      ¬(pt 32+x=pt 13 ∨ pt 32+x=pt 15 ∨ pt 32+x=pt 21 ∨ pt 32+x=pt 23):=by decide +kernel
    have eq:t=pt 32:=by
      change markedPair2 k=pt 32
      rw [k2]
      rfl
    exact h x xOpts (eq ▸ tOpts)
  have key: ∃ s:Fin 2,t=pairedRow s ∧ U=triangle (otherRow s) (pt 32):=by
    exact (by decide +kernel : ∀ i j k:Fin 3,(i≠j ∧ j≠k ∧ i≠k)→k≠2→
      ∃ s:Fin 2,markedPair2 k=pairedRow s ∧
        triangle (markedPair2 i) (markedPair2 j)=triangle (otherRow s) (pt 32)) i j k hij only
  obtain ⟨s,hS,hU⟩:=key
  refine ⟨s,x,xOpts,?_⟩
  change H.positive=U∪V at eO
  rw [eO,hU,vf,hS,posTwo]

end Binary57.EightOdd
