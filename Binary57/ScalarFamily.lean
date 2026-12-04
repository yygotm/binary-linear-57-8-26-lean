import Binary57.ScalarLinearEquiv
import Binary57.BinaryScalarIndex
import Binary57.ScalarSolve
namespace Binary57.LocalPrices
open BinaryBasics CodeArithmetic PairNormal ScalarLinear
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

 

structure ScalarFamily (r d:ℕ) where
  h:ℕ
  height:Fin 64→ℕ
  bit:Fin 64→F
  step:Word 6
  basis:Fin 5→Word 6
  side:F
  zeroRows:Fin r→Word 5
  pivots:Finset (Fin 16)
  red:Fin 16→Word r
  free:Fin d↪Fin 16
  expand:Fin 16→Word d
  masks:List ℕ

variable {r d:ℕ} (A:ScalarFamily r d)

def ScalarFamily.mass (x:Word 6):ℤ:=A.height ⟨idx x,index_lt x⟩
def ScalarFamily.sliceMap : (Word 5×F)→ₗ[F] Word 6 := sliceBasis A.basis A.step
def ScalarFamily.row (i:Fin r):Word 16:=features (A.zeroRows i)

structure ScalarFamily.Valid {r d:ℕ} (A:ScalarFamily r d) : Prop where
  independent:∀ p,A.sliceMap p=0→p=0
  zero:∀ i,A.sliceMap (A.zeroRows i,A.side)≠0 ∧ A.mass (A.sliceMap (A.zeroRows i,A.side))=0
  parityEven:∀ x:Word 5,(A.mass (A.sliceMap (x,A.side)):F)=0
  parityOdd:∀ x:Word 5,A.sliceMap (x,A.side+1)≠0→(A.mass (A.sliceMap (x,A.side+1)):F)=1
  pivots:∀ a∈A.pivots,∀ j∈A.pivots,(∑ i,A.red a i*A.row i j)=(if a=j then 1 else 0)
  free:Finset.univ.image A.free=Finset.univ \ A.pivots
  expand:∀ (a:Fin 16) (j:Fin d),A.expand a j=
    if a∈A.pivots then ∑ i,A.red a i*A.row i (A.free j) else if A.free j=a then 1 else 0
  masks:∀ c:Word d,∃ b∈A.masks,∀ i:Fin 16,dot (A.expand i) c=mask16 b i

noncomputable def ScalarFamily.slice (V:A.Valid):(Word 5×F)≃ₗ[F] Word 6 := by
  have H:A.sliceMap.ker=⊥:=LinearMap.ker_eq_bot'.mpr V.independent
  have inj:Function.Injective A.sliceMap:=LinearMap.ker_eq_bot.mp H
  have sur:Function.Surjective A.sliceMap:=
    ((Fintype.bijective_iff_injective_and_card A.sliceMap).mpr ⟨inj,by decide⟩).2
  exact LinearEquiv.ofBijective A.sliceMap ⟨inj,sur⟩

theorem ScalarFamily.coeff_exists (V:A.Valid) (b:Word 16)
    (zero:∀ i,poly b (A.zeroRows i)=0) :
    ∃ a∈A.masks,b=mask16 a := by
  have z (i:Fin r):dot (A.row i) b=0:=zero i
  obtain ⟨c,eq⟩:=solve A.row A.pivots A.red V.pivots A.free V.free b z
  obtain ⟨k,mem,law⟩:=V.masks c
  refine ⟨k,mem,funext (fun i=>?_ )⟩
  rw [←law i,eq i]
  unfold dot
  simp only [V.expand]
  by_cases hp:i∈A.pivots
  · simp only [hp,ite_true,show ∀ x:F,-x=x by decide]
  · simp only [hp,ite_false,ite_mul,one_mul,zero_mul]

end Binary57.LocalPrices
