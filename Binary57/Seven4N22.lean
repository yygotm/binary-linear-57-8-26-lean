import Binary57.Seven4Data
namespace Binary57.LocalPrices.Seven4.N22
open BinaryBasics CodeArithmetic
open Fifteen36 (qPoint Record)
open scoped BigOperators Classical
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

def record (i:Fin 16):Record := #[⟨4,[(0,-1)],#[10,2,2,2,6,6,2,2,2,6,6,2,6,2,6,2,2,6,6,6,2,6,2,2,2,2,2,6,2,2,6]⟩,⟨4,[(0,-1),(2,-1),(29,-1)],#[10,2,2,2,2,6,2,2,6,6,6,6,6,2,6,2,6,6,6,2,2,6,2,6,2,2,2,6,6,2,6]⟩,⟨8,[(0,-1),(6,-1),(8,-1),(14,1)],#[20,4,4,4,12,12,4,4,4,12,12,4,12,4,12,4,4,12,12,12,4,12,4,4,4,4,4,12,4,4,12]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨8,[(0,-1),(9,-1),(22,-1),(31,1)],#[20,4,4,4,12,12,4,4,4,12,12,4,12,4,12,4,4,12,12,12,4,12,4,4,4,4,4,12,4,4,12]⟩,⟨4,[(0,-1),(11,-1),(20,-1)],#[10,2,6,2,6,6,2,2,6,2,6,2,6,2,6,2,2,6,6,2,2,6,6,2,2,2,2,6,6,6,6]⟩,⟨4,[(0,-1),(13,-1),(16,-1)],#[10,6,2,2,2,6,6,2,6,6,2,6,6,6,6,2,2,6,6,6,2,6,2,2,2,2,2,6,2,2,6]⟩,⟨8,[(2,-1),(13,-1),(16,-1),(31,1)],#[20,4,4,4,12,12,4,4,4,12,12,4,12,4,12,4,4,12,12,12,4,12,4,4,4,4,4,12,4,4,12]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩][i.val]!
def total (i:Fin 16):ℤ := #[24,28,28,20,16,16,20,16,16,16,28,28,28,28,16,16][i.val]!
def survivors : List ℕ := []
def valid (i:Fin 16):Prop :=
  let b:=form i
  (12<base b ∧ total i≤base b ∨
    scalarCheck (record i).table (row 22 b) 22 (record i).char (total i-base b)=true) ∧
  ((total i≤12) ↔ i.val∈survivors) ∧
  (∀ j:Fin 31,(row 22 b j).parity=(high (mask16 b) (qPoint j)+(0:F)).val)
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
end Binary57.LocalPrices.Seven4.N22
