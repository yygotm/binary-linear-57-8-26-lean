import Binary57.NineSupportGram
import Binary57.IsotropicSplit
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
variable {C:BinaryCode 57} (D:Chart C 6 2)

noncomputable def evalPoints {n:ℕ} (z:Fin n→Word 6):Word 6→ₗ[F] Word n :=
  LinearMap.pi fun i=>D.quotientPair (z i)
def combinePoints {n:ℕ} (z:Fin n→Word 6):Word n→ₗ[F] Word 6 :=
  ∑ i,(LinearMap.proj i).smulRight (z i)
theorem combine_eq {n:ℕ} (z:Fin n→Word 6) (a:Word n) :
    combinePoints z a=∑ i,a i • z i := by simp [combinePoints,LinearMap.smulRight_apply]
theorem eval_combine {n:ℕ} (z:Fin n→Word 6) (a:Word n) (x:Word 6) :
    D.quotientPair (combinePoints z a) x=dot a (D.evalPoints z x) := by
  rw [combine_eq]; simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,dot,smul_eq_mul]
  rfl

theorem eval_onto {n:ℕ} (z:Fin n→Word 6)
    (hr:Module.finrank F (radical C)=2) (inj:Function.Injective (combinePoints z)) :
    Function.Surjective (D.evalPoints z) := by
  let E:=D.evalPoints z
  apply LinearMap.range_eq_top.mp
  by_contra ne
  obtain ⟨l,nl,h⟩:=E.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr ne)
  let a:Word n:=fun i=>l (unit n i)
  have rep (x:Word n):l x=dot a x:=by
    conv_lhs => rw [←decompose x]
    simp only [map_sum,map_smul,dot,a,smul_eq_mul,mul_comm]
  have zer : D.quotientPair (combinePoints z a)=0 := by
    apply LinearMap.ext; intro x
    have k:E x∈E.range:=⟨x,rfl⟩
    have u:l (E x)=0:=h k
    rw [LinearMap.zero_apply,D.eval_combine z a x,←rep]; exact u
  have p:combinePoints z a=0:=(D.quotientPair_inj hr) (zer.trans (map_zero _).symm)
  have az:a=0:=inj (p.trans ((combinePoints z).map_zero).symm)
  apply nl
  apply LinearMap.ext; intro x
  rw [rep,az]
  simp [dot]

theorem pairwise_one_relation {n:ℕ} (z:Fin n→Word 6)
    (gram:∀ i j,D.quotientPair (z i) (z j)=if i=j then 0 else 1)
    (a:Word n) (zero:combinePoints z a=0) :
    ∀ i,a i=∑ j:Fin n,a j := by
  intro i
  have h:=D.eval_combine z a (z i)
  rw [zero,map_zero,LinearMap.zero_apply,dot] at h
  have row (j:Fin n):a j*D.evalPoints z (z i) j=a j-(if j=i then a j else 0) := by
    change a j*D.quotientPair (z j) (z i)=_
    rw [gram]; split_ifs <;> simp
  simp only [row,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  exact (sub_eq_zero.mp h.symm).symm

end Binary57.Chart
