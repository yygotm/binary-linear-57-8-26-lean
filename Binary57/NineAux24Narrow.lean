import Binary57.NineAux24Relabel
import Mathlib.Algebra.CharP.Pi

namespace Binary57.NineAux24
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2660000

def freeIndex (i:Fin 3):Fin 7:=i.natAdd 4
def miss7 (i:Fin 3):Word 7:=1+unit 7 (freeIndex i)
def f4 (i j:Fin 7) (pair:Word 7):Word 7:=pair+unit 7 i+unit 7 j
def pairSwap7 : Equiv.Perm (Fin 7):=(Equiv.swap 0 2).trans (Equiv.swap 1 3)

def markedNarrow : Word 7:=unit 7 4+unit 7 5
def selectedNarrow : Finset (Word 7):=
  {miss7 0,miss7 1,miss7 2,markedNarrow,f4 4 6 first7,f4 5 6 second7}

def index43 : Fin 4 ⊕ Fin 3 ≃ Fin 7:=finSumFinEquiv
def freePerm (e:Equiv.Perm (Fin 3)):Equiv.Perm (Fin 7):=
  index43.symm.trans ((Equiv.sumCongr (Equiv.refl _) e).trans index43)

theorem free_perm_l (p:Equiv.Perm (Fin 3)) (i:Fin 4):
    freePerm p (index43 (Sum.inl i))=index43 (Sum.inl i):=by
  unfold freePerm
  rw [Equiv.trans_apply,index43.symm_apply_apply]
  rfl

theorem free_perm_r (p:Equiv.Perm (Fin 3)) (i:Fin 3):
    freePerm p (index43 (Sum.inr i))=freeIndex (p i):=by
  unfold freePerm
  rw [Equiv.trans_apply,index43.symm_apply_apply]
  rfl

theorem free_perm_inv (e:Equiv.Perm (Fin 3)) (y:Word 7):
    sevenInside false (Binary57.Cost.permute (freePerm e) y)↔sevenInside false y:=by
  apply seven_inside_permute
  · funext i
    obtain ⟨k,rfl⟩:=index43.surjective i
    cases k with
    | inl i =>
      change first7 (freePerm e (index43 (Sum.inl i)))=_
      rw [free_perm_l]
      rfl
    | inr j =>
      change first7 (freePerm e (index43 (Sum.inr j)))=_
      rw [free_perm_r]
      change first7 (freeIndex (e j))=first7 (freeIndex j)
      exact (by decide : ∀ i j:Fin 3,first7 (freeIndex i)=first7 (freeIndex j)) _ _
  · funext i
    obtain ⟨k,rfl⟩:=index43.surjective i
    cases k with
    | inl i =>
      change second7 (freePerm e (index43 (Sum.inl i)))=_
      rw [free_perm_l]
      rfl
    | inr j =>
      change second7 (freePerm e (index43 (Sum.inr j)))=_
      rw [free_perm_r]
      change second7 (freeIndex (e j))=second7 (freeIndex j)
      exact (by decide : ∀ i j:Fin 3,second7 (freeIndex i)=second7 (freeIndex j)) _ _

theorem free_perm_miss (p:Equiv.Perm (Fin 3)) (i:Fin 3):
    Binary57.Cost.permute (freePerm p) (miss7 (p i))=miss7 i:=by
  funext j
  obtain ⟨k,rfl⟩:=index43.surjective j
  cases k with
  | inl j =>
    change miss7 (p i) (freePerm p (index43 (Sum.inl j)))=_
    rw [free_perm_l]
    change miss7 (p i) (index43 (Sum.inl j))=miss7 i (index43 (Sum.inl j))
    exact (by decide : ∀ i k:Fin 3,∀ j:Fin 4,
      miss7 i (index43 (Sum.inl j))=miss7 k (index43 (Sum.inl j))) _ _ _
  | inr j =>
    change miss7 (p i) (freePerm p (index43 (Sum.inr j)))=_
    rw [free_perm_r]
    change miss7 (p i) (freeIndex (p j))=miss7 i (freeIndex j)
    have h : ∀ i j:Fin 3,miss7 i (freeIndex j)=if i=j then 0 else 1:=by decide
    rw [h,h,if_congr p.injective.eq_iff rfl rfl]

theorem narrow_four (x:Word 7) (h:sevenInside false x) (w:wt x=4)
    (cw:wt (x+miss7 2)=4):
    x=f4 4 6 first7 ∨ x=f4 5 6 first7 ∨ x=f4 4 6 second7 ∨ x=f4 5 6 second7:=
  (by decide +kernel : ∀ x:Word 7,sevenInside false x→wt x=4→wt (x+miss7 2)=4→
    x=f4 4 6 first7 ∨ x=f4 5 6 first7 ∨ x=f4 4 6 second7 ∨ x=f4 5 6 second7) x h w cw

theorem pair_swap_perm (x:Word 7):
    sevenInside false (Binary57.Cost.permute pairSwap7 x)↔sevenInside false x:=
  (by decide +kernel : ∀ x:Word 7,sevenInside false (Binary57.Cost.permute pairSwap7 x)↔sevenInside false x) x

theorem choose_three_perm (i j k:Fin 3) (ij:i≠j) (ik:i≠k) (jk:j≠k):
    ∃ e:Equiv.Perm (Fin 3),e 0=i∧e 1=j∧e 2=k:=by
  let f:Fin 3→Fin 3:=![i,j,k]
  have fi:Function.Injective f:=(by decide : ∀ i j k:Fin 3,
    i≠j→i≠k→j≠k→∀ a b:Fin 3,(![i,j,k]:Fin 3→Fin 3) a=![i,j,k] b→a=b) i j k ij ik jk
  exact ⟨Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩,rfl,rfl,rfl⟩

theorem normal_narrow (s u v t a b:Word 7)
    (us:u+v=s) (ab:a+b=t) (uv:u≠v) (ut:u≠t) (vt:v≠t)
    (hu:sevenInside false u) (hv:sevenInside false v) (ht:sevenInside false t)
    (ha:sevenInside false a) (wa:wt a=4) (wb:wt b=4)
    (wu:wt u=6) (wv:wt v=6) (wt0:wt t=6):
    ∃ p:Equiv.Perm (Fin 7), (∀ x,sevenInside false (Binary57.Cost.permute p x)↔sevenInside false x) ∧
      Binary57.Cost.permute p s=markedNarrow ∧
      ({s,u,v,t,a,b}:Finset (Word 7)).image (Binary57.Cost.permute p)=selectedNarrow:=by
  have high (x:Word 7) (h:sevenInside false x) (w:wt x=6):∃ i:Fin 3,x=miss7 i:=
    (by decide +kernel : ∀ x:Word 7,sevenInside false x→wt x=6→∃ i:Fin 3,x=miss7 i) x h w
  obtain ⟨i,rfl⟩:=high u hu wu
  obtain ⟨j,rfl⟩:=high v hv wv
  obtain ⟨k,rfl⟩:=high t ht wt0
  obtain ⟨e,e0,e1,e2⟩:=choose_three_perm i j k (fun h=>uv (congrArg miss7 h))
    (fun h=>ut (congrArg miss7 h)) (fun h=>vt (congrArg miss7 h))
  let p:=freePerm e
  let P:=Binary57.Cost.permute p
  have u0:P (miss7 i)=miss7 0:=e0 ▸ free_perm_miss e 0
  have v0:P (miss7 j)=miss7 1:=e1 ▸ free_perm_miss e 1
  have t0:P (miss7 k)=miss7 2:=e2 ▸ free_perm_miss e 2
  have s0:P s=markedNarrow:=by rw [←us,map_add,u0,v0]; decide
  have sum:P a+P b=miss7 2:=by rw [←map_add,ab,t0]
  have cb:P a+miss7 2=P b:=by
    rw [←sum,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have pa:wt (P a)=4:=(Chart.ExcessEvaluation.coordinate_permute_wt p a).trans wa
  have pb:wt (P a+miss7 2)=4:=by rw [cb,Chart.ExcessEvaluation.coordinate_permute_wt p b,wb]
  have e':P a=f4 4 6 first7 ∨ P a=f4 5 6 first7 ∨ P a=f4 4 6 second7 ∨ P a=f4 5 6 second7:=
    narrow_four (P a) ((free_perm_inv e a).mpr ha) pa pb
  have image (z:Equiv.Perm (Fin 7)) :
      ({s,miss7 i,miss7 j,miss7 k,a,b}:Finset (Word 7)).image (Binary57.Cost.permute (z.trans p))=
      ({Binary57.Cost.permute z markedNarrow,Binary57.Cost.permute z (miss7 0),
        Binary57.Cost.permute z (miss7 1),Binary57.Cost.permute z (miss7 2),
        Binary57.Cost.permute z (P a),Binary57.Cost.permute z (P a+miss7 2)}:Finset (Word 7)):=by
    simp only [Finset.image_insert,Finset.image_singleton]
    change ({Binary57.Cost.permute z (P s),Binary57.Cost.permute z (P (miss7 i)),
      Binary57.Cost.permute z (P (miss7 j)),Binary57.Cost.permute z (P (miss7 k)),
      Binary57.Cost.permute z (P a),Binary57.Cost.permute z (P b)}:Finset (Word 7))=_
    rw [s0,u0,v0,t0,cb]
  rcases e' with h|h|h|h
  · refine ⟨(Equiv.refl _).trans p,free_perm_inv e,s0,?_⟩
    rw [image,h]
    decide
  · refine ⟨pairSwap7.trans p,fun x=>(pair_swap_perm (P x)).trans (free_perm_inv e x),?_,?_⟩
    · change Binary57.Cost.permute pairSwap7 (P s)=_
      rw [s0]; decide
    · rw [image,h]; decide
  · refine ⟨pairSwap7.trans p,fun x=>(pair_swap_perm (P x)).trans (free_perm_inv e x),?_,?_⟩
    · change Binary57.Cost.permute pairSwap7 (P s)=_
      rw [s0]; decide
    · rw [image,h]; decide
  · refine ⟨(Equiv.refl _).trans p,free_perm_inv e,s0,?_⟩
    rw [image,h]
    decide

end Binary57.NineAux24
