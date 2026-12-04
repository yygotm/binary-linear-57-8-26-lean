import Binary57.Seven4Data
namespace Binary57.LocalPrices.Seven4.N18
open BinaryBasics CodeArithmetic
open Fifteen36 (qPoint Record)
open scoped BigOperators Classical
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

def record (i:Fin 16):Record := #[⟨4,[(0,1)],#[10,2,2,2,6,6,2,2,2,6,6,2,6,2,6,2,2,6,6,6,2,6,2,2,2,2,2,6,2,2,6]⟩,⟨4,[(31,-1)],#[10,2,2,2,-6,6,2,2,-2,6,6,-2,6,2,6,2,-2,6,6,-6,2,6,2,-2,2,2,2,6,-2,2,6]⟩,⟨16,[(0,1),(6,1),(8,1),(14,-3)],#[0,8,8,8,24,0,0,8,8,24,24,8,24,8,24,0,0,24,24,24,8,0,0,8,8,8,8,24,8,8,24]⟩,⟨0,[],#[]⟩,⟨8,[(3,-1),(7,-1),(18,-1),(20,-1),(21,-1),(23,-1)],#[20,4,4,4,12,12,4,-12,4,12,12,4,12,4,12,4,4,12,12,12,4,12,4,4,4,4,4,12,4,4,12]⟩,⟨8,[(9,-1),(15,-1),(21,-1),(23,-1),(26,-1),(30,-1)],#[20,4,4,4,12,12,4,4,4,12,12,4,12,4,12,4,4,12,12,12,4,12,4,4,-12,4,4,12,4,4,12]⟩,⟨0,[],#[]⟩,⟨8,[(9,-1),(15,-1),(18,-1),(22,-1),(29,-1),(31,-1)],#[20,4,4,4,12,12,4,4,-12,12,12,4,12,4,12,4,4,12,12,12,4,12,4,4,4,4,4,12,4,4,12]⟩,⟨8,[(7,-1),(14,-1),(23,-1),(24,-1),(25,-1),(31,-1)],#[20,4,4,4,12,-36,4,4,4,12,12,4,12,4,12,4,4,12,12,12,4,12,4,4,4,4,4,12,4,4,12]⟩,⟨8,[(5,-1),(14,-1),(23,-1),(25,-1),(26,-1),(31,-1)],#[20,4,4,4,12,12,4,4,4,12,12,4,12,4,12,4,4,12,12,12,4,12,-12,4,4,4,4,12,4,4,12]⟩,⟨4,[(31,-1)],#[10,2,2,2,6,-6,2,2,-2,6,6,2,6,2,-6,2,2,-6,6,-6,2,6,2,2,2,2,-2,6,-2,2,6]⟩,⟨4,[(31,-1)],#[10,2,-2,2,6,6,2,2,-2,-6,6,2,6,2,6,2,2,6,6,-6,2,6,-2,2,2,2,2,6,-2,-2,6]⟩,⟨4,[(29,-1)],#[10,-2,2,2,-6,6,-2,2,-2,6,-6,-2,6,-2,6,2,2,6,6,6,2,6,2,2,2,2,2,6,2,2,6]⟩,⟨4,[(31,-1)],#[10,2,2,2,-6,6,2,2,-2,6,6,-2,6,2,6,2,2,6,-6,6,2,-6,2,2,2,-2,2,6,2,2,-6]⟩,⟨8,[(3,-1),(14,-1),(21,-1),(27,-1),(29,-1),(30,-1)],#[20,4,4,4,12,12,-12,4,4,12,12,4,12,4,12,4,4,12,12,12,4,12,4,4,4,4,4,12,4,4,12]⟩,⟨8,[(3,-1),(12,-1),(23,-1),(25,-1),(30,-1),(31,-1)],#[20,4,4,4,12,12,4,4,4,12,12,4,12,4,12,4,4,12,12,12,4,-36,4,4,4,4,4,12,4,4,12]⟩][i.val]!
def total (i:Fin 16):ℤ := #[18,26,22,20,30,30,20,30,26,30,22,26,26,22,30,26][i.val]!
def survivors : List ℕ := [0]
def valid (i:Fin 16):Prop :=
  let b:=form i
  (18<base b ∧ total i≤base b ∨
    scalarCheck (record i).table (row 18 b) 18 (record i).char (total i-base b)=true) ∧
  ((total i≤18) ↔ i.val∈survivors) ∧
  (∀ j:Fin 31,(row 18 b j).parity=(high (mask16 b) (qPoint j)+(1:F)).val)
instance (i:Fin 16):Decidable (valid i) := by dsimp only [valid]; infer_instance
private def block (i:Fin 4) (j:Fin 4):Fin 16 := ⟨4*i.val+j.val,by omega⟩
private theorem checked0:∀ j:Fin 4,valid (block 0 j) := by decide +kernel
private theorem checked1:∀ j:Fin 4,valid (block 1 j) := by decide +kernel
private theorem checked2:∀ j:Fin 4,valid (block 2 j) := by decide +kernel
private theorem checked3:∀ j:Fin 4,valid (block 3 j) := by decide +kernel
theorem checked (i:Fin 16):valid i := by
  let a:Fin 4:=⟨i.val/4,by omega⟩
  let j:Fin 4:=⟨i.val%4,by omega⟩
  have e:block a j=i:=Fin.ext (by change 4*(i.val/4)+i.val%4=i.val; omega)
  suffices t:∀ a:Fin 4,valid (block a j) from e ▸ t a
  intro a
  fin_cases a
  · exact checked0 j
  · exact checked1 j
  · exact checked2 j
  · exact checked3 j
end Binary57.LocalPrices.Seven4.N18
