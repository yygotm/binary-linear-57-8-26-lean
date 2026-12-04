import Binary57.OddFifteenTriples
import Binary57.OddThirteenStar

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

def freeA (b:Bool):Word 8:=if b then bits8 3 else bits8 24
def freeB (b:Bool):Word 8:=if b then bits8 192 else bits8 96
def freeIndex (b:Bool) (i:Fin 3):Fin 8:=(if b then ![3,4,5] else ![0,1,2]) i
def freeSix (b:Bool) (i:Fin 3):Word 8:=fullEight+unit 8 (freeIndex b i)+unit 8 (if b then 2 else 7)
def freeFour (b:Bool) (i j:Fin 3) (r:Bool):Word 8:=
  unit 8 (freeIndex b i)+unit 8 (freeIndex b j)+(if r then freeB b else freeA b)

def freeOmega (b:Bool):Finset (Word 8):=
  tripleSet (freeSix b 1) (freeFour b 1 2 false) ∪ tripleSet (freeSix b 2) (freeFour b 2 1 true)

theorem free_counts :
    (∀ b:Bool,longCounts (freeA b) (freeB b) 0=if b then 3 else 1) ∧
    (∀ b:Bool,shortCounts (freeA b) (freeB b) 0=if b then 1 else 3) ∧
    (∀ b:Bool,pairs (shortCounts (freeA b) (freeB b)) (longCounts (freeA b) (freeB b))=
      if b then [(2,0),(0,2),(0,0)] else [(0,2),(0,2),(0,0)]):=by decide

theorem free_six_words :
    ∀ b:Bool,∀ x:Word 8,oddSpace (freeA b) (freeB b) x→wt x=6→∃ j:Fin 3,freeSix b j=x:=by decide +kernel

theorem free_four_choice :
    ∀ b:Bool,∀ i j:Fin 3,i≠j→∀ x:Word 8,oddSpace (freeA b) (freeB b) x→
      wt x=4→wt (freeSix b i+x)=4→
      ∃ r:Bool,x=freeFour b i j r∨freeSix b i+x=freeFour b i j r:=by decide +kernel

def freeOrder (i:Fin 6):Equiv.Perm (Fin 3):=
  (![Equiv.refl _,Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 1 2,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2),(Equiv.swap 1 2).trans (Equiv.swap 0 1)] :
    Fin 6→Equiv.Perm (Fin 3)) i

def freePerm (b:Bool) (i:Fin 6):Equiv.Perm (Fin 8):=
  let u:=freeIndex b 0
  let v:=freeIndex b 1
  let w:=freeIndex b 2
  (![Equiv.refl _,Equiv.swap u v,Equiv.swap u w,Equiv.swap v w,
    (Equiv.swap v w).trans (Equiv.swap u v),(Equiv.swap u v).trans (Equiv.swap v w)] :
    Fin 6→Equiv.Perm (Fin 8)) i

theorem free_perm_law :
    ∀ b:Bool,∀ p:Fin 6,
      Cost.permute (freePerm b p) firstThree=firstThree ∧
      (∀ x,twoChecks (freeA b) (freeB b) x↔twoChecks (freeA b) (freeB b) (Cost.permute (freePerm b p) x)) ∧
      (∀ i,Cost.permute (freePerm b p) (freeSix b i)=freeSix b (freeOrder p i)) ∧
      (∀ i j r,Cost.permute (freePerm b p) (freeFour b i j r)=freeFour b (freeOrder p i) (freeOrder p j) r):=by decide +kernel

private theorem one_six_image {Ω:Finset (Word 8)} (X:PositiveFrame Ω)
    (b c:Bool) (i j:Fin 3) (ij:i≠j) (six:∀ x∈Ω,oddSpace (freeA b) (freeB b) x∧(wt x=4∨wt x=6))
    (count:((Finset.univ:Finset (Fin 3)).filter (fun a=>wt (X.rows c a)=6)).card=1)
    (root:freeSix b i∈Finset.univ.image (X.rows c)):
    ∃ r:Bool,Finset.univ.image (X.rows c)=tripleSet (freeSix b i) (freeFour b i j r):=by
  obtain ⟨k,_,k0⟩:=Finset.mem_image.mp root
  let A:Finset (Fin 3):=Finset.univ.filter (fun a=>wt (X.rows c a)=6)
  have w:wt (X.rows c k)=6:=k0.symm ▸ ((by decide : ∀ b:Bool,∀ i:Fin 3,wt (freeSix b i)=6) b i)
  have A1:A={k}:=by
    obtain ⟨l,eq⟩:=Finset.card_eq_one.mp count
    change A={l} at eq
    have hm:k∈A:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩
    rw [eq,Finset.mem_singleton] at hm
    rw [eq,hm]
  obtain ⟨u,ku⟩:=(by decide : ∀ k:Fin 3,∃ u:Fin 3,k≠u) k
  let y:=X.rows c u
  have f:=X.image_pair c k u ku
  rw [k0] at f
  change _=tripleSet (freeSix b i) y at f
  have y4:wt y=4:=(six _ (X.row_mem c u)).2.resolve_right (fun r=>by
    have m:u∈A:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩
    rw [A1,Finset.mem_singleton] at m
    exact ku m.symm)
  have sum_mem:freeSix b i+y∈Finset.univ.image (X.rows c):=by
    rw [f]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨v,_,ve⟩:=Finset.mem_image.mp sum_mem
  have w4:wt (freeSix b i+y)=4:=(six _ (ve ▸ X.row_mem c v)).2.resolve_right (fun r=>by
    have m:v∈A:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,ve.symm ▸ r⟩
    rw [A1,Finset.mem_singleton] at m
    have z:(freeSix b i)+y=freeSix b i:=ve.symm.trans (m ▸ k0)
    have e:y=0:=add_left_cancel (z.trans (add_zero _).symm)
    rw [e,show wt (0:Word 8)=0 by decide] at y4
    omega)
  obtain ⟨r,e⟩:=free_four_choice b i j ij y (six _ (X.row_mem c u)).1 y4 w4
  refine ⟨r,?_⟩
  rcases e with e|e
  · simpa only [e] using f
  · have q:freeSix b i+freeFour b i j r=y:=by
      rw [←e,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
    rw [f,tripleSet,tripleSet,q,←e]
    ext w
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto

theorem free_geometry {Ω:Finset (Word 8)} (X:PositiveFrame Ω) (b:Bool) (s:Word 8)
    (sp:oddSpace (freeA b) (freeB b) s) (ws:wt s=6) (ns:s∉Ω)
    (all:∀ x∈Ω,oddSpace (freeA b) (freeB b) x∧(wt x=4∨wt x=6))
    (count:∀ c:Bool,((Finset.univ:Finset (Fin 3)).filter (fun i=>wt (X.rows c i)=6)).card=1):
    ∃ p:Equiv.Perm (Fin 8),Cost.permute p firstThree=firstThree ∧
      (∀ x,twoChecks (freeA b) (freeB b) x↔twoChecks (freeA b) (freeB b) (Cost.permute p x)) ∧
      Cost.permute p s=freeSix b 0 ∧ Ω.image (Cost.permute p)=freeOmega b:=by
  obtain ⟨sI,rfl⟩:=free_six_words b s sp ws
  have choose (c:Bool):∃ i:Fin 3,freeSix b i∈Finset.univ.image (X.rows c):=by
    obtain ⟨k,eq⟩:=Finset.card_eq_one.mp (count c)
    have u:k∈((Finset.univ:Finset (Fin 3)).filter (fun i=>wt (X.rows c i)=6)):=by
      rw [eq]
      exact Finset.mem_singleton_self _
    obtain ⟨i,e⟩:=free_six_words b (X.rows c k) (all _ (X.row_mem c k)).1 (Finset.mem_filter.mp u).2
    exact ⟨i,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,e.symm⟩⟩
  obtain ⟨i,i0⟩:=choose false
  obtain ⟨j,j0⟩:=choose true
  have inΩ (c:Bool) (x:Word 8) (m:x∈Finset.univ.image (X.rows c)):x∈Ω:=by
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp m
    exact X.row_mem c k
  have disj:Disjoint (Finset.univ.image (X.rows false)) (Finset.univ.image (X.rows true)):=by
    rw [Finset.disjoint_left]
    intro x a b
    obtain ⟨k,_,e⟩:=Finset.mem_image.mp a
    obtain ⟨l,_,f⟩:=Finset.mem_image.mp b
    exact X.disjoint k l (e.trans f.symm)
  have iS:i≠sI:=fun h=>ns (h ▸ inΩ false _ i0)
  have jS:j≠sI:=fun h=>ns (h ▸ inΩ true _ j0)
  have ij:i≠j:=fun h=>(Finset.disjoint_left.mp disj) i0 (h.symm ▸ j0)
  obtain ⟨r,e1⟩:=one_six_image X b false i j ij all (count false) i0
  obtain ⟨q,e2⟩:=one_six_image X b true j i ij.symm all (count true) j0
  have n:r≠q:=by
    intro e
    have z:freeFour b i j r=freeFour b j i q:=by rw [e]; unfold freeFour; abel
    have both : freeFour b i j r ∈ Finset.univ.image (X.rows false) := by
      rw [e1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    apply Finset.disjoint_left.mp disj both
    rw [z,e2]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h : ∀ s i j:Fin 3,i≠s→j≠s→i≠j→∀ r q:Bool,r≠q→
    ∃ p:Fin 6,freeOrder p s=0∧
     ((freeOrder p i=1∧freeOrder p j=2∧r=false∧q=true)∨
      (freeOrder p i=2∧freeOrder p j=1∧r=true∧q=false)):=by decide +kernel
  obtain ⟨p,ps,rp⟩:=h sI i j iS jS ij r q n
  obtain ⟨f,t,ls,lf⟩:=free_perm_law b p
  let V:=Cost.permute (freePerm b p)
  have image (i j:Fin 3) (r:Bool):
      (tripleSet (freeSix b i) (freeFour b i j r)).image V=
      tripleSet (freeSix b (freeOrder p i)) (freeFour b (freeOrder p i) (freeOrder p j) r):=by
    unfold tripleSet
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,map_add,ls,lf]
  refine ⟨freePerm b p,f,t,(ls sI).trans (congrArg (freeSix b) ps),?_⟩
  conv_lhs => rw [X.images,e1,e2,Finset.image_union,image,image]
  unfold freeOmega
  rcases rp with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · rw [a,b,c,d]
  · rw [a,b,c,d,Finset.union_comm]

def lastA : Word 8:=bits8 3
def lastB : Word 8:=bits8 120
theorem last_counts : shortCounts lastA lastB 0=1 ∧ longCounts lastA lastB 0=1 ∧
  pairs (shortCounts lastA lastB) (longCounts lastA lastB)=[(2,0),(0,4),(0,0)]:=by decide

theorem last_impossible {Ω:Finset (Word 8)} (X:PositiveFrame Ω)
    (m:∀ x∈Ω,oddSpace lastA lastB x∧wt x=4):False:=by
  have rule : ∀ x:Word 8,oddSpace lastA lastB x→wt x=4→x 0=0→x=lastB:=by decide +kernel
  have get (b:Bool):∃ i:Fin 3,X.rows b i=lastB:=by
    have e:=congrFun (X.sum b) 0
    rw [Finset.sum_apply,Fin.sum_univ_three] at e
    have k:∃ i:Fin 3,X.rows b i 0=0:=by
      by_contra! h
      have a (i:Fin 3):X.rows b i 0=1:=(Binary60.Low.bitCases _).resolve_left (h i)
      rw [a,a,a] at e
      exact (by decide : (1:F)+1+1≠0) e
    obtain ⟨i,e⟩:=k
    exact ⟨i,rule _ (m _ (X.row_mem b i)).1 (m _ (X.row_mem b i)).2 e⟩
  obtain ⟨i,a⟩:=get false
  obtain ⟨j,b⟩:=get true
  exact X.disjoint i j (a.trans b.symm)

end Binary57.EightOdd
