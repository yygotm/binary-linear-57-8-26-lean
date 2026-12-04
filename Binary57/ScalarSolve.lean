import Binary57.ScalarCoefficients
namespace Binary57.ScalarLinear
open BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

 

theorem solve {n m k:ℕ} (rows:Fin m→Word n) (Y:Finset (Fin n))
    (R:Fin n→Word m)
    (piv:∀ a∈Y,∀ j∈Y,(∑ i,R a i*rows i j)=(if a=j then 1 else 0))
    (free:Fin k↪Fin n) (all:Finset.univ.image free=Finset.univ \ Y)
    (b:Word n) (zero:∀ i,dot (rows i) b=0) :
    ∃ c:Word k,∀ a:Fin n,
      b a=if a∈Y then -(∑ j:Fin k,(∑ i,R a i*rows i (free j))*c j) else
        ∑ j:Fin k,if free j=a then c j else 0 := by
  let c:Word k:=fun i=>b (free i)
  refine ⟨c,fun a=>?_⟩
  by_cases h:a∈Y
  · rw [if_pos h,complete rows Y R piv b zero _ h,←all,Finset.sum_image free.injective.injOn]
  · rw [if_neg h]
    have ma:a∈Finset.univ.image free:=all ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp ma
    simp only [free.injective.eq_iff,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true,c]
end Binary57.ScalarLinear
