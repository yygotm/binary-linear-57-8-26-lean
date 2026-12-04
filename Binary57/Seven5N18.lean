import Binary57.Seven5Data
namespace Binary57.LocalPrices.Seven5.N18
open BinaryBasics CodeArithmetic
open Fifteen36 (qPoint Record)
open scoped BigOperators Classical
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

def record (i:Fin 64):Record := #[⟨4,[(0,1)],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,10,6,6,2,6,2,2,6,6,2,2,6,2,6,6,2]⟩,⟨16,[(1,1),(13,-3),(16,-1),(28,-1)],#[0,-8,0,8,8,8,8,8,8,8,8,-8,0,-8,0,0,24,0,8,24,8,8,24,24,8,8,24,0,24,0,8]⟩,⟨16,[(0,1),(3,1),(4,1),(7,-3)],#[8,8,0,8,8,8,8,0,8,8,0,8,8,8,8,0,24,24,0,24,8,8,24,0,8,8,0,8,24,24,8]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨16,[(0,1),(3,1),(11,-3),(24,-1)],#[4,4,-4,-4,4,4,-4,12,4,4,12,12,4,4,12,0,24,24,0,0,8,8,0,24,8,8,24,8,24,24,8]⟩,⟨16,[(0,1),(14,-3),(18,-1),(28,-1)],#[-8,8,8,8,8,0,0,8,8,0,0,-8,-8,8,8,0,0,24,8,24,8,8,24,24,8,8,24,0,0,24,8]⟩,⟨4,[(15,-1)],#[2,2,-2,2,2,2,2,2,2,2,2,-2,2,2,-2,-10,6,6,-2,6,2,2,6,6,2,2,6,-2,6,6,-2]⟩,⟨4,[(19,-1)],#[2,2,-2,-2,2,2,-2,-2,2,2,-2,-2,2,2,-2,10,6,6,2,6,2,2,6,6,2,2,6,2,6,6,2]⟩,⟨8,[(14,-1),(18,-1),(19,-1),(31,-1)],#[0,8,0,0,0,0,0,0,0,0,0,-8,0,8,0,20,12,12,4,12,4,4,12,12,4,4,12,4,12,12,4]⟩,⟨4,[(23,-1)],#[2,2,-2,2,2,2,2,-2,2,2,-2,2,2,2,2,10,6,6,2,-6,2,2,-6,6,2,2,6,-2,6,6,-2]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨4,[(27,-1)],#[2,2,-2,-2,2,2,-2,2,2,2,2,2,2,2,2,10,6,6,2,6,2,2,6,-6,2,2,-6,-2,6,6,-2]⟩,⟨8,[(13,-1),(17,-1),(19,-1),(31,-1)],#[8,0,0,0,0,0,0,0,0,0,0,-8,8,0,0,20,12,12,4,12,4,4,12,12,4,4,12,4,12,12,4]⟩,⟨4,[(31,-1)],#[2,2,-2,2,2,2,2,2,2,2,2,-2,2,2,-2,10,6,6,2,-6,2,2,-6,-6,2,2,-6,2,6,6,2]⟩,⟨4,[(21,-1)],#[2,-2,2,2,2,2,2,-2,2,-2,2,2,2,2,2,10,6,6,2,6,-2,2,-6,6,2,2,6,2,-6,6,-2]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨4,[(22,-1)],#[-2,2,2,2,2,2,2,-2,-2,2,2,2,2,2,2,10,6,6,2,6,2,-2,-6,6,2,2,6,2,6,-6,-2]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨4,[(25,-1)],#[2,-2,2,-2,2,-2,2,2,2,2,2,2,2,2,2,10,6,6,2,6,2,2,6,6,-2,2,-6,2,-6,6,-2]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨4,[(26,-1)],#[-2,2,2,-2,-2,2,2,2,2,2,2,2,2,2,2,10,6,6,2,6,2,2,6,6,2,-2,-6,2,6,-6,-2]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨4,[(28,-1)],#[-2,-2,-2,2,2,2,2,2,2,2,2,-2,-2,-2,-2,10,6,6,2,6,2,2,6,6,2,2,6,2,6,6,2]⟩,⟨4,[(29,-1)],#[2,-2,2,2,2,2,2,2,2,2,2,-2,2,-2,2,10,-6,6,-2,6,2,2,6,6,2,2,6,2,-6,6,-2]⟩,⟨8,[(11,-1),(24,-1),(28,-1),(31,-1)],#[0,0,-8,0,0,0,0,8,0,0,8,0,0,0,0,20,12,12,4,12,4,4,12,12,4,4,12,4,12,12,4]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨8,[(7,-1),(20,-1),(28,-1),(31,-1)],#[0,0,-8,8,0,0,8,0,0,0,0,0,0,0,0,20,12,12,4,12,4,4,12,12,4,4,12,4,12,12,4]⟩,⟨4,[(30,-1)],#[-2,2,2,2,2,2,2,2,2,2,2,-2,-2,2,2,10,6,-6,-2,6,2,2,6,6,2,2,6,2,6,-6,-2]⟩,⟨4,[(31,-1)],#[2,2,-2,2,2,2,2,2,2,2,2,-2,2,2,-2,10,-6,-6,2,6,2,2,6,6,2,2,6,2,-6,-6,2]⟩,⟨4,[(31,-1)],#[2,2,-2,2,-2,-2,2,2,-2,-2,2,-2,2,2,-2,10,6,6,2,6,2,2,6,6,2,2,6,2,6,6,2]⟩,⟨8,[(2,-1),(19,-1),(30,-1),(31,-1)],#[0,8,0,0,0,0,0,0,0,0,0,-8,0,8,0,20,12,12,4,12,4,4,12,12,4,4,12,4,12,12,4]⟩,⟨8,[(8,-1),(27,-1),(28,-1),(31,-1)],#[0,0,-8,0,0,0,0,8,0,0,8,0,0,0,0,20,12,12,4,12,4,4,12,12,4,4,12,4,12,12,4]⟩,⟨0,[],#[]⟩,⟨0,[],#[]⟩,⟨8,[(4,-1),(23,-1),(28,-1),(31,-1)],#[0,0,-8,8,0,0,8,0,0,0,0,0,0,0,0,20,12,12,4,12,4,4,12,12,4,4,12,4,12,12,4]⟩,⟨8,[(1,-1),(19,-1),(29,-1),(31,-1)],#[8,0,0,0,0,0,0,0,0,0,0,-8,8,0,0,20,12,12,4,12,4,4,12,12,4,4,12,4,12,12,4]⟩,⟨4,[(31,-1)],#[2,2,-2,2,2,2,2,2,2,2,2,-2,2,2,-2,10,6,6,2,6,-2,-2,6,6,-2,-2,6,2,6,6,2]⟩][i.val]!
def total (i:Fin 64):ℤ := #[14,18,18,20,20,18,18,18,22,26,22,20,20,22,26,14,26,20,20,20,24,20,20,20,20,24,26,20,20,20,20,20,20,26,24,20,20,20,20,20,24,20,20,20,26,20,20,20,22,22,26,20,20,26,22,14,30,26,26,20,20,26,26,22][i.val]!
def survivors : List ℕ := [0,1,2,5,6,7,15,55]
def valid (i:Fin 64):Prop :=
  let b:=form i
  (18<base b ∧ total i≤base b ∨
    scalarCheck (record i).table (row 18 b) 18 (record i).char (total i-base b)=true) ∧
  ((total i≤18) ↔ i.val∈survivors) ∧
  (∀ j:Fin 31,(row 18 b j).parity=(high (mask16 b) (qPoint j)+(1:F)).val)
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
end Binary57.LocalPrices.Seven5.N18
