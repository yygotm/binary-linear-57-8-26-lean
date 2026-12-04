import Binary58.Statement
import CodeArithmetic.Weight
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Binary57.Control
open BinaryBasics CodeArithmetic
open scoped BigOperators

 
 
private def columns : Array Nat :=
  #[1, 2, 4, 8, 11, 16, 32, 56, 62, 41, 49, 44, 64, 91, 94, 73, 82, 79, 103, 122, 121, 117, 118, 112, 109, 109, 128, 157, 155, 152, 148, 179, 211, 234, 255, 252, 231, 215, 204, 209, 216, 221, 192, 183, 175, 178, 187, 189, 160, 150, 149, 142, 132, 130, 129, 135, 116, 30]

private def entry (i : Fin 8) (j : Fin 58) : F :=
  if (columns[j.val]!).testBit i.val then 1 else 0

private def encode : Word 8 →ₗ[F] Word 58 where
  toFun x j := ∑ i, x i * entry i j
  map_add' x y := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by ext j; simp [← Finset.mul_sum, mul_assoc]

 
set_option maxRecDepth 131072 in
set_option maxHeartbeats 16000000 in
private theorem messageBound :
    ∀ a b c d e f g h : F, ![a,b,c,d,e,f,g,h] ≠ (0 : Word 8) →
      26 ≤ hammingNorm (encode ![a,b,c,d,e,f,g,h]) := by decide

private theorem weightBound (x : Word 8) (hx : x ≠ 0) : 26 ≤ hammingNorm (encode x) := by
  have he : ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] = x := by ext i; fin_cases i <;> rfl
  simpa only [he] using messageBound (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (he ▸ hx)

private theorem parameters : Module.finrank F encode.range = 8 ∧
    ∀ x ∈ encode.range, x ≠ 0 → 26 ≤ hammingNorm x := by
  have hk : LinearMap.ker encode = ⊥ := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hx
      by_contra hn
      have h := weightBound x hn
      rw [hx] at h
      simp at h
    · rintro rfl
      exact map_zero _
  constructor
  · have h := encode.finrank_range_add_finrank_ker
    rw [hk] at h
    simpa [Word, F, Module.finrank_pi] using h
  · rintro y ⟨x,rfl⟩ hn
    exact weightBound x (fun h => hn (h ▸ map_zero encode))

theorem exists58 : ∃ C : Submodule (ZMod 2) (Fin 58 → ZMod 2),
    Module.finrank (ZMod 2) C = 8 ∧ ∀ x ∈ C, x ≠ 0 → 26 ≤ hammingNorm x :=
  ⟨encode.range, parameters⟩

 
def witness : Word 58 := encode ![0,0,0,0,0,0,1,0]

theorem has_word_26 : ∃ x ∈ encode.range, hammingNorm x = 26 :=
  ⟨witness, ⟨![0,0,0,0,0,0,1,0],rfl⟩, by decide⟩

 
theorem exists58_exact : ∃ C : Submodule (ZMod 2) (Fin 58 → ZMod 2),
    Module.finrank (ZMod 2) C = 8 ∧ (∀ x ∈ C, x ≠ 0 → 26 ≤ hammingNorm x) ∧
      ∃ y ∈ C, hammingNorm y = 26 :=
  ⟨encode.range, parameters.1, parameters.2, has_word_26⟩

theorem not_noCode58 : ¬ Binary58.NoCode 58 8 26 := fun h => h exists58
#print axioms not_noCode58
end Binary57.Control
