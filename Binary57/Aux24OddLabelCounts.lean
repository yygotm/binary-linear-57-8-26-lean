import Binary57.Aux24EightBlocks
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 1900000

abbrev Counts := Fin 4→ℕ

def distribution (n:ℕ):List Counts:=
  (List.range (n+1)).flatMap fun a=>
    (List.range (n+1-a)).flatMap fun b=>
      (List.range (n+1-a-b)).map fun c=>![a,b,c,n-a-b-c]

theorem distribution_complete (n:ℕ) (v:Counts) (sum:(∑ i,v i)=n):
    v∈distribution n :=by
  rw [Fin.sum_univ_four] at sum
  refine List.mem_flatMap.mpr ⟨v 0,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨v 1,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_map.mpr ⟨v 2,List.mem_range.mpr (by omega),?_⟩
  have e:n-v 0-v 1-v 2=v 3:=by omega
  funext i
  fin_cases i <;> first | exact e | rfl

def omittedPairs (a b:Counts):ℕ:=∑ i:Fin 4,a i*b i

def legalOddLabels (a b:Counts) (t:Fin 3):Prop :=
  a 1%2=a 2%2 ∧ a 2%2=a 3%2 ∧
  b 1%2=b 2%2 ∧ b 2%2=b 3%2 ∧
  (∀ j:Fin 3,2∣a j.succ+b j.succ) ∧
  ((a 1+b 1+a 3+b 3)%4≠0 ∨ (a 2+b 2+a 3+b 3)%4≠0) ∧
  (∀ i:Fin 3,∃ j:Fin 3,j≠i ∧ 0<a j.succ+b j.succ) ∧
  1≤omittedPairs a b ∧ 22+2*omittedPairs a b=4*(8-t.val)

instance (a b:Counts) (t:Fin 3):Decidable (legalOddLabels a b t):=by
  unfold legalOddLabels
  infer_instance

def pairs (a b:Counts):List (ℕ×ℕ):=
  [(a 1,b 1),(a 2,b 2),(a 3,b 3)]

def oddCases (a b:Counts) (t:Fin 3):Prop :=
  (a 0=3 ∧ b 0=1 ∧ (pairs a b).Perm [(0,2),(0,2),(0,0)] ∧ omittedPairs a b=3 ∧ t=1) ∨
  (a 0=1 ∧ b 0=3 ∧ (pairs a b).Perm [(2,0),(0,2),(0,0)] ∧ omittedPairs a b=3 ∧ t=1) ∨
  (a 0=1 ∧ b 0=1 ∧ (pairs a b).Perm [(2,2),(0,2),(0,0)] ∧ omittedPairs a b=5 ∧ t=0) ∨
  (a 0=0 ∧ b 0=0 ∧ (pairs a b).Perm [(1,3),(1,1),(1,1)] ∧ omittedPairs a b=5 ∧ t=0) ∨
  (a 0=1 ∧ b 0=1 ∧ (pairs a b).Perm [(2,0),(0,4),(0,0)] ∧ omittedPairs a b=1 ∧ t=2)

instance (a b:Counts) (t:Fin 3):Decidable (oddCases a b t):=by
  unfold oddCases
  infer_instance

theorem integer_odd_cases :
    ∀ a∈distribution 3,∀ b∈distribution 5,∀ t:Fin 3,legalOddLabels a b t → oddCases a b t :=
  by decide +kernel

theorem odd_label_counts (a b:Counts) (t:Fin 3)
    (a3:(∑ i,a i)=3) (b5:(∑ i,b i)=5)
    (valid:legalOddLabels a b t):oddCases a b t:=
  integer_odd_cases a (distribution_complete 3 a a3) b (distribution_complete 5 b b5) t valid

end Binary57.EightOdd
