import Binary57.CostCoverage
import Binary57.Interpolation
namespace Binary57.Cost
open BinaryBasics CodeArithmetic
open scoped BigOperators

def fieldBit (b : Bool) : F := if b then 1 else 0
def unpack {k : ℕ} (x : Nat) : Word k := fun i => fieldBit (x.testBit i.val)
def packSet {k : ℕ} (S : Finset (Fin k)) : Nat := ∑ i∈S,2^i.val

theorem bit_add (a b : Bool) : fieldBit (a ^^ b)=fieldBit a+fieldBit b := by revert a b; decide

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

 

theorem quad_basis_point : ∀ S : Finset (Fin 6),S.card≤2 →
    truthMono (packSet S) ∈ quadMasks ∧
    ∀ x : Fin 64,fieldBit ((truthMono (packSet S)).testBit x.val)=mono S (unpack x.val) := by
  decide +kernel

theorem mask_quadratic {f : Word 6 → F} (d : degreeLE 2 f) :
    ∃ q,QuadraticMask q ∧ ∀ x : Fin 64,fieldBit (q.testBit x.val)=f (unpack x.val) := by
  obtain ⟨A,le,eq⟩ := anf_of_degree d
  have combine (S : Finset (Finset (Fin 6))) (small : ∀ t∈S,t.card≤2) :
      ∃ q,QuadraticMask q ∧ ∀ x : Fin 64,fieldBit (q.testBit x.val)=∑ t∈S,mono t (unpack x.val) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,.zero,fun x => by simp [fieldBit]⟩
    | insert t S nt ih =>
      obtain ⟨q,hq,rep⟩ := ih (fun b hb => small b (Finset.mem_insert_of_mem hb))
      obtain ⟨hm,pt⟩ := quad_basis_point t (small t (Finset.mem_insert_self t S))
      refine ⟨_,.add _ _ hm hq,fun x => ?_⟩
      rw [Nat.testBit_xor,bit_add,pt,rep,Finset.sum_insert nt]
  obtain ⟨q,hq,rep⟩ := combine A le
  exact ⟨q,hq,fun x => (rep x).trans (eq _).symm⟩

def wantedBit (n windex : Nat) : Bool := !(n==48 && windex==0)
def mandated (n x : Nat) (w : Array Nat) : Bool :=
  if n=48 then x==0 || w[x]! == 2 else w[64+x]! == 3

theorem interp_congr (ns : Nodes) (a b : Nat)
    (h : ∀ e∈ns,a.testBit e.1=b.testBit e.1) : interp ns a=interp ns b := by
  induction ns with
  | nil => simp [interp]
  | cons e t ih =>
    obtain ⟨x,d⟩ := e
    simp only [interp,h _ List.mem_cons_self,ih (fun v hv => h _ (List.mem_cons_of_mem _ hv))]

theorem complete_chart (s : Scheme) (n : Nat) (w : Array Nat) (wanted : Nat) (entries : List Nat)
    (identity : quadMasks.all (fun m => interp (s.forced++s.free) m == m)=true)
    (nodes : s.forced.all (fun e => e.1<64 && mandated n e.1 w &&
       wanted.testBit e.1 == wantedBit n e.1)=true)
    (preset : interp s.forced wanted=s.preset)
    (covered : s.image.all (fun u => !viable n u w || entries.contains u)=true)
    {q : Nat} (quad : QuadraticMask q)
    (restr : ∀ i<64,mandated n i w=true → q.testBit i=wantedBit n i)
    (cost : viable n q w=true) : q ∈ entries := by
  apply cover_implies_mem s covered _ cost
  apply scheme_complete s identity quad
  rw [← preset]
  apply interp_congr
  intro e he
  have tests := List.all_eq_true.mp nodes e he
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at tests
  exact (restr _ tests.1.1 tests.1.2).trans tests.2.symm

end Binary57.Cost
