import Binary57.ThirteenFortyFirstModels
import Binary57.TwoTriangleIncidence
import Binary57.ThirteenFortyModel4Verified
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks LocalPrices FortyChart PairNormal
open LocalPrices.EvenAux
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2450000

def longTriple : Finset (Word 6) := triangle (pt 12) (pt 20)

def freePos (i:Fin 3):Fin 8:=⟨3+i.val,by omega⟩

def admissibleFours (i:Fin 3) : Finset (Word 6) :=
  (modelLayer 3).filter (fun x=>modelWeight x=4 ∧
    ∀ l:Fin 3,l≠i→blockEmbed x (freePos l)=0)

def threeSet (i:Fin 3):Finset (Word 6):=longTriple∪admissibleFours i

theorem three_pairs : pairRows 3=longTriple := by decide +kernel
theorem active_three (i:Fin 3):
    (∑ x∈longTriple,((blockEmbed x (freePos i)).val:ℤ))=2 :=
  (by decide +kernel : ∀ i:Fin 3,(∑ x∈longTriple,((blockEmbed x (freePos i)).val:ℤ))=2) i
theorem fours_card (i:Fin 3):(admissibleFours i).card=3 :=
  (by decide +kernel : ∀ i:Fin 3,(admissibleFours i).card=3) i

variable {C:BinaryCode 57} {D:Chart C 6 2} (H:FortyChart D)

theorem positive_row_three (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=13)
    (s:D.markSum=0) (w:mass (D.auxG 6)=40) (kind:H.m=3):
    ∃ i:Fin 3,H.positive=threeSet i := by
  obtain ⟨a,b,c,d,sep,nA,nB,eq⟩:=H.positive_triangles
  have cT:longTriple⊆H.positive:=by rw [←three_pairs,←kind]; exact H.positive_contains_twos
  have alt := positive_fixed_triangle nA nB (by decide : pt 12≠pt 20)
    (by decide : pt 12≠0) (by decide : pt 20≠0) eq cT
  have form:∃ V:Finset (Word 6),V.card=3 ∧ Disjoint longTriple V ∧ H.positive=longTriple∪V := by
    rcases alt with sA|sB
    · change triangle a b=longTriple at sA
      rw [sA] at sep eq
      exact ⟨triangle c d,nB,sep,eq⟩
    · change triangle c d=longTriple at sB
      rw [sB] at sep eq
      exact ⟨triangle a b,nA,sep.symm,eq.trans (Finset.union_comm _ _)⟩
  obtain ⟨V,n,sep,eq⟩:=form
  have five (x:Word 6) (xv:x∈V):x∈H.positive := eq.symm ▸ Finset.mem_union_right _ xv
  have layer (x:Word 6) (xv:x∈V):x∈modelLayer 3:=by
    obtain ⟨p,e,_⟩:=(H.in_positive x).mp (five x xv)
    have r:= (H.checks x).mp (e ▸ p.property)
    rw [kind] at r
    simp only [modelLayer,Finset.mem_filter,Finset.mem_univ,true_and,inModel,decide_eq_true_eq]
    exact r
  have w4 (x:Word 6) (xv:x∈V):modelWeight x=4:=by
    have cl:=(H.positive_admissible hk ev hf br hr m s w).2 x (five x xv)
    apply cl.resolve_left
    intro e
    have l:x∈pairRows 3:=Finset.mem_filter.mpr ⟨layer x xv,e⟩
    rw [three_pairs] at l
    exact Finset.disjoint_left.mp sep l xv
  obtain ⟨j,hj⟩:=H.positive_bit_count hk ev hf br hr m s w
  have inj:Function.Injective freePos:=fun x y e=>Fin.ext (by
    have h:=congrArg Fin.val e
    change 3+x.val=3+y.val at h
    omega)
  have forbid (l:Fin 3) (n:freePos l≠j) (x:Word 6) (hx:x∈V):blockEmbed x (freePos l)=0:=by
    have h:=hj (freePos l)
    dsimp only at h
    rw [if_neg n,eq,Finset.sum_union sep,active_three] at h
    have row (x:Word 6) (_:x∈V):0≤((blockEmbed x (freePos l)).val:ℤ):=Int.natCast_nonneg _
    have z: (∑ x∈V,((blockEmbed x (freePos l)).val:ℤ))=0:=by omega
    have this: ((blockEmbed x (freePos l)).val:ℤ)=0:=(Finset.sum_eq_zero_iff_of_nonneg row).mp z x hx
    exact (ZMod.val_injective 2) (by exact_mod_cast this)
  obtain ⟨i,hn⟩:∃ i:Fin 3,∀ l:Fin 3,l≠i→freePos l≠j:=by
    by_cases h:∃ i,freePos i=j
    · obtain ⟨i,hi⟩:=h
      exact ⟨i,fun l nl e=>nl (inj (e.trans hi.symm))⟩
    · exact ⟨0,fun l _ e=>h ⟨l,e⟩⟩
  have contain:V⊆admissibleFours i:=fun x hx=>
    Finset.mem_filter.mpr ⟨layer x hx,w4 x hx,fun l ne=>forbid l (hn l ne) x hx⟩
  have same:V=admissibleFours i:=Finset.eq_of_subset_of_card_le contain (by rw [n,fours_card])
  exact ⟨i,eq.trans (congrArg (fun s=>longTriple∪s) same)⟩

def threePerm (i:Fin 3) : Equiv.Perm (Fin 8):=Equiv.swap (freePos i) 3

def threeUpdate (i:Fin 3) (x:Word 6):Word 6:=
  takeBlock (fun j=>blockEmbed x (threePerm i j))


end Binary57.EightOdd
