import Binary57.SymplecticCode
import Binary57.MaskMeaning
namespace Binary57.Symplectic
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

 

def blockWeight (k x : Nat) := 2*((List.range k).filter (fun i => x.testBit (2*i) || x.testBit (2*i+1))).length
def blockQ (k x : Nat) : Bool := blockWeight k x / 2 % 2 == 1
def blockOdd (k x : Nat) : Bool := (blockWeight k x+6)/4%2==1
def modelMass (k : Nat) := ((List.range 256).filter (blockOdd k)).length
def gramBool (k : Nat) (s : Bool) (i j : Fin 8) : Bool :=
  ((List.range 256).filter (fun x => blockOdd k x && (blockQ k x == s) && x.testBit i.val && x.testBit j.val)).length%2==1
def targetGram (k : Nat) (i j : Fin 8) : Bool :=
  decide ((k = 4 ∧ i.val / 2 = j.val / 2 ∧ i ≠ j) ∨ (k = 3 ∧ 6 ≤ i.val ∧ 6 ≤ j.val ∧ i ≠ j))

theorem model_mass_table : modelMass 2%4=0 ∧ modelMass 3%4=0 ∧ modelMass 4%4=2 := by decide +kernel
theorem model_gram_table : ∀ k∈[2,3,4],∀ s i j,gramBool k s i j=targetGram k i j := by
  intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl <;> decide +kernel

 
theorem model_weight4 : ∀ x : Fin 256,wt (model 2 4 (Cost.unpack x.val))=blockWeight 2 x.val := by decide +kernel
theorem model_weight6 : ∀ x : Fin 256,wt (model 3 2 (Cost.unpack x.val))=blockWeight 3 x.val := by decide +kernel
theorem model_weight8 : ∀ x : Fin 256,wt (model 4 0 (Cost.unpack x.val))=blockWeight 4 x.val := by decide +kernel
end Binary57.Symplectic
