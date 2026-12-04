import Binary57.EllipticFourTables
import Binary57.EllipticPairLaws
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {C:BinaryCode 57}
def zKind : Kind57→ℤ | none=>0 | some (_,v)=>if v then 1 else 0
def nKind : Kind57→ℤ | none=>0 | some (i,_)=>nScalar i
def wKind : Kind57→ℤ | none=>0 | some (i,_)=>wtRow i
def bKind : Kind57→ℤ | none=>0 | some (i,v)=>bRow i (if v then 1 else 0)
def chiKind : Kind57→ℤ | none=>1 | some (i,_)=>signRow i
def uKind (i:Fin 4) (t:Kind57):ℤ:=![zKind t,nKind t,57-2*wKind t,28-2*bKind t] i
def tKind (i:Fin 4) (t:Kind57):ℤ:=![57-2*wKind t,28-2*bKind t,256*zKind t,256*nKind t] i
def pivotKind : Kind57:=some (4,false)

theorem kind_fields (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44) (x:C) :
    zKind (kind57 x)=Z57 x ∧ nKind (kind57 x)=N x ∧ wKind (kind57 x)=(wt x.val:ℤ) ∧
    bKind (kind57 x)=auxWeight x ∧ chiKind (kind57 x)=chi x := by
  by_cases zero:x=0
  · subst x; simp [kind57,zKind,nKind,wKind,bKind,chiKind,Z57_zero hr hf,N,halfBit,wt,auxWeight,dot,chi,sign]
  have h:=index_meaning hd ev top x zero; have q:=profile_values hk hd ev hf hi ell hr empty top x zero
  have w:(wt x.val:ℤ)=wtRow (wtIndex x):=by unfold wtRow; exact_mod_cast h.2.2
  have n:=N_at_index hd ev top x zero
  rcases Z57_bit hr hi x with z|z <;>
    simp only [kind57,if_neg zero,z,show decide ((0:ℤ)=1)=false by decide,decide_true,zKind,nKind,wKind,bKind,chiKind,
      Bool.false_eq_true,ite_false,ite_true,Nat.mod_eq_of_lt h.1,w,n,q.1,q.2.1,z,and_self]
    
theorem kind_functions (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44) (i:Fin 4) (x:C) :
    uKind i (kind57 x)=source4 i x ∧ tKind i (kind57 x)=target4 i x := by
  obtain ⟨a,b,c,d,_⟩:=kind_fields hk hd ev hf hi ell hr empty top x
  simp only [uKind,tKind,source4,target4,Az,Bn,a,b,c,d,and_self]

theorem pivot_exists (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44) : ∃ c:C,kind57 c=pivotKind := by
  have j:=(weights_and_flags hk hd ev hf hi ell hr empty top).2.1
  have p:(bucket C 4).Nonempty:=Finset.card_pos.mp (by change ((bucket C 4).card:ℤ)=1 at j; omega)
  obtain ⟨c,mem⟩:=p; obtain ⟨nz,e⟩:=Finset.mem_filter.mp mem
  have ne: c≠0:=(Finset.mem_erase.mp nz).1
  have q:=q_at_index hd ev top c ne; rw [e] at q
  have zero:=Z57_nonsing hr empty (by simpa using q)
  refine ⟨c,?_⟩; simp [kind57,ne,e,zero,pivotKind]
end Binary57.Marks
