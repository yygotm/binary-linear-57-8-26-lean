import Binary57.Seven5Data
namespace Binary57.LocalPrices.Seven5.N22
open BinaryBasics CodeArithmetic
open Fifteen36 (qPoint Record)
open scoped BigOperators Classical
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

def record (i:Fin 64):Record := #[⟨4,[(0,-80),(16,-79)],#[318,318,318,318,318,318,318,318,318,318,318,318,318,318,318,10,6,6,2,6,2,2,6,6,2,2,6,2,6,6,2]⟩,⟨8,[(0,-1),(1,-1),(12,-1),(13,1)],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,20,12,12,4,12,4,4,12,12,4,4,12,4,12,12,4]⟩,⟨8,[(0,-1),(3,-1),(4,-1),(7,1)],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,20,12,12,4,12,4,4,12,12,4,4,12,4,12,12,4]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨8,[(0,-1),(3,-1),(8,-1),(11,1)],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,20,12,12,4,12,4,4,12,12,4,4,12,4,12,12,4]⟩,⟨8,[(0,-1),(2,-1),(12,-1),(14,1)],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,20,12,12,4,12,4,4,12,12,4,4,12,4,12,12,4]⟩,⟨24,[(0,-6),(3,-5),(12,-5)],#[12,12,32,12,8,8,12,12,8,8,12,32,12,12,32,0,36,36,32,36,8,8,36,36,8,8,36,32,36,36,32]⟩,⟨4,[(0,-80),(3,-1),(16,-80)],#[318,318,322,322,318,318,322,322,318,318,322,322,318,318,322,10,6,6,2,6,2,2,6,6,2,2,6,2,6,6,2]⟩,⟨0,[],#[]⟩,⟨8,[(0,-1),(3,-1),(20,-1),(23,1)],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,20,12,12,4,12,4,4,12,12,4,4,12,4,12,12,4]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨4,[(0,-1),(3,-1),(24,-1)],#[2,2,6,6,2,2,6,2,2,2,2,2,2,2,2,10,6,6,2,6,2,2,6,2,2,2,2,6,6,6,6]⟩,⟨0,[],#[]⟩,⟨4,[(3,-1)],#[-2,-2,2,2,2,2,2,2,2,2,2,2,-2,-2,2,10,6,6,2,6,-2,-2,6,6,-2,-2,6,2,6,6,2]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨4,[(0,-80),(12,-1),(16,-80)],#[322,322,322,318,318,318,318,318,318,318,318,322,322,322,322,10,6,6,2,6,2,2,6,6,2,2,6,2,6,6,2]⟩,⟨8,[(0,-1),(12,-1),(17,-1),(29,1)],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,20,12,12,4,12,4,4,12,12,4,4,12,4,12,12,4]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨8,[(0,-1),(12,-1),(18,-1),(30,1)],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,20,12,12,4,12,4,4,12,12,4,4,12,4,12,12,4]⟩,⟨4,[(12,-1)],#[2,2,2,-2,2,2,-2,-2,2,2,-2,2,2,2,2,10,6,6,2,6,-2,-2,6,6,-2,-2,6,2,6,6,2]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨24,[(3,-11),(12,-11),(16,-6)],#[12,12,56,12,32,32,12,12,32,32,12,56,12,12,56,0,36,36,32,36,56,56,36,36,56,56,36,32,36,36,32]⟩][i.val]!
def total (i:Fin 64):ℤ := #[336,24,24,20,20,24,24,20,340,16,24,20,20,24,16,20,16,20,20,20,24,20,20,20,20,24,16,20,20,20,20,20,20,16,24,20,20,20,20,20,24,20,20,20,16,20,20,20,340,24,16,20,20,16,24,20,16,16,16,20,20,16,16,24][i.val]!
def survivors : List ℕ := []
def valid (i:Fin 64):Prop :=
  let b:=form i
  (12<base b ∧ total i≤base b ∨
    scalarCheck (record i).table (row 22 b) 22 (record i).char (total i-base b)=true) ∧
  ((total i≤12) ↔ i.val∈survivors) ∧
  (∀ j:Fin 31,(row 22 b j).parity=(high (mask16 b) (qPoint j)+(0:F)).val)
instance (i:Fin 64):Decidable (valid i) := by dsimp only [valid]; infer_instance
private def block (i:Fin 16) (j:Fin 4):Fin 64 := ⟨4*i.val+j.val,by omega⟩
private theorem checked0:∀ j:Fin 4,valid (block 0 j) := by decide +kernel
private theorem checked1:∀ j:Fin 4,valid (block 1 j) := by decide +kernel
private theorem checked2:∀ j:Fin 4,valid (block 2 j) := by decide +kernel
private theorem checked3:∀ j:Fin 4,valid (block 3 j) := by decide +kernel
private theorem checked4:∀ j:Fin 4,valid (block 4 j) := by decide +kernel
private theorem checked5:∀ j:Fin 4,valid (block 5 j) := by decide +kernel
private theorem checked6:∀ j:Fin 4,valid (block 6 j) := by decide +kernel
private theorem checked7:∀ j:Fin 4,valid (block 7 j) := by decide +kernel
private theorem checked8:∀ j:Fin 4,valid (block 8 j) := by decide +kernel
private theorem checked9:∀ j:Fin 4,valid (block 9 j) := by decide +kernel
private theorem checked10:∀ j:Fin 4,valid (block 10 j) := by decide +kernel
private theorem checked11:∀ j:Fin 4,valid (block 11 j) := by decide +kernel
private theorem checked12:∀ j:Fin 4,valid (block 12 j) := by decide +kernel
private theorem checked13:∀ j:Fin 4,valid (block 13 j) := by decide +kernel
private theorem checked14:∀ j:Fin 4,valid (block 14 j) := by decide +kernel
private theorem checked15:∀ j:Fin 4,valid (block 15 j) := by decide +kernel
theorem checked (i:Fin 64):valid i := by
  let a:Fin 16:=⟨i.val/4,by omega⟩
  let j:Fin 4:=⟨i.val%4,by omega⟩
  have e:block a j=i:=Fin.ext (by change 4*(i.val/4)+i.val%4=i.val; omega)
  suffices t:∀ a:Fin 16,valid (block a j) from e ▸ t a
  intro a
  fin_cases a
  · exact checked0 j
  · exact checked1 j
  · exact checked2 j
  · exact checked3 j
  · exact checked4 j
  · exact checked5 j
  · exact checked6 j
  · exact checked7 j
  · exact checked8 j
  · exact checked9 j
  · exact checked10 j
  · exact checked11 j
  · exact checked12 j
  · exact checked13 j
  · exact checked14 j
  · exact checked15 j
end Binary57.LocalPrices.Seven5.N22
