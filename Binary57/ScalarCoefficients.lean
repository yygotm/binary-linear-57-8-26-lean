import Binary57.ScalarLinear
namespace Binary57.ScalarLinear
open BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def termSet {m:ℕ} (a:Nat) : Finset (Fin m) := Finset.univ.filter (fun i=>a.testBit i.val)
def coefficients5 : Fin 16 → ℕ :=
  fun i=>#[0,1,2,4,8,16,3,5,9,17,6,10,18,12,20,24][i.val]!
def coefficients6 : Fin 22 → ℕ :=
  fun i=>#[0,1,2,4,8,16,32,3,5,9,17,33,6,10,18,34,12,20,36,24,40,48][i.val]!

 

theorem coefficients {m n:ℕ} (S:Fin n→Finset (Fin m)) (inj:Function.Injective S)
    (coverage:∀ t:Finset (Fin m),t.card≤2→∃ i,S i=t)
    (f:Word m→F) (d:degreeLE 2 f) :
    ∃ b:Word n,∀ x,f x=dot (fun i=>mono (S i) x) b := by
  obtain ⟨A,lo,eq⟩:=anf_of_degree d
  let b:Word n:=fun i=>if S i∈A then 1 else 0
  refine ⟨b,fun x=>?_⟩
  have image:A=(Finset.univ.filter (fun i=>S i∈A)).image S := by
    ext t; constructor
    · intro ht
      obtain ⟨i,rfl⟩:=coverage t (lo t ht)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩,rfl⟩
    · intro ht
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ht
      exact (Finset.mem_filter.mp hi).2
  rw [eq,image,Finset.sum_image inj.injOn,Finset.sum_filter]
  symm
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:S i∈A <;> simp [b,h]

theorem coefficients5_inj : Function.Injective (fun i=>termSet (m:=5) (coefficients5 i)) := by decide +kernel
theorem coefficients6_inj : Function.Injective (fun i=>termSet (m:=6) (coefficients6 i)) := by decide +kernel

theorem coefficient_vector5 (f:Word 5→F) (d:degreeLE 2 f) :
    ∃ b:Word 16,∀ x,f x=dot (fun i=>mono (termSet (coefficients5 i)) x) b :=
  coefficients _ coefficients5_inj (by decide +kernel) f d

theorem coefficient_vector6 (f:Word 6→F) (d:degreeLE 2 f) :
    ∃ b:Word 22,∀ x,f x=dot (fun i=>mono (termSet (coefficients6 i)) x) b :=
  coefficients _ coefficients6_inj (by decide +kernel) f d
end Binary57.ScalarLinear
