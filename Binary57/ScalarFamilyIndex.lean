import Binary57.ScalarFamilyFit
import Binary57.BinaryScalarIndex
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r d:ℕ} (A:ScalarFamily r d)

structure FamilyIndex {r d:ℕ} (A:ScalarFamily r d) where
  input:Fin 64→Word 5×F
  correct:∀ i,A.sliceMap (input i)=pt i.val

def FamilyIndex.parity (I:FamilyIndex A) (n b:ℕ) (i:Fin 64):ℕ :=
  let x:=I.input i
  (if x.2=A.side then poly (mask16 b) x.1 else
    high (mask16 b) x.1+(if A.side=1 then (((n-2*A.h)/4:ℕ):F) else 0)).val

def FamilyIndex.base (I:FamilyIndex A) (n b:ℕ) (i:Fin 63):ℕ :=
  let v:=A.height i.succ
  if v%2=0 then (v-1)*(I.parity A n b i.succ) else 0

def FamilyIndex.minCost (I:FamilyIndex A) (n b:ℕ):ℕ :=
  (List.ofFn fun i:Fin 63=>I.base A n b i).sum

def ScalarFamily.squares (A:ScalarFamily r d):ℤ:=
  ((List.ofFn (fun i:Fin 63=>(A.height i.succ:ℤ)^2)).sum:ℤ)

def ScalarFamily.budget (A:ScalarFamily r d) (n:ℕ):ℤ:=
  (4*A.squares-64*(n:ℤ)+(n:ℤ)^2)/16

variable {C:BinaryCode 57} {D:Chart C 6 2} (M:MassModel D A.mass) (V:A.Valid)

theorem ScalarFamily.mass_point (i:Fin 63):A.mass (point i)=A.height i.succ := by
  unfold ScalarFamily.mass
  rw [show (⟨idx (point i),index_lt _⟩:Fin 64)=i.succ from Fin.ext (pointIndex i)]

theorem ScalarFamily.budget_eq (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (ub:delta C≠128) (ξ:Word 2) (ne:ξ≠0)
    (n:ℕ) (size:(D.group (dotHom ξ)).card=n) :
    (∑ x∈Finset.univ.erase 0,D.loss (M.coord x) ξ)=A.budget n := by
  have square:(∑ x∈Finset.univ.erase 0,(A.mass x)^2)=A.squares := by
    unfold ScalarFamily.squares
    rw [←sum_nonzero (fun x=>(A.mass x)^2),List.sum_ofFn]
    simp only [A.mass_point]
  have h:=M.loss_total hk ev hi ub ξ ne
  dsimp only at h
  rw [square,size] at h
  unfold ScalarFamily.budget
  omega

theorem FamilyIndex.parity_fit (I:FamilyIndex A) (P:Fit M (A.slice V) A.side ξ)
    (h:D.halfMass (M.coord 0) ξ=(j:ℕ)) (hv:j=(n-2*A.h)/4)
    (b:ℕ) (coeff:P.coeff=mask16 b) (i:Fin 64) :
    (P.half (pt i.val):F).val=I.parity A n b i := by
  have ix:(A.slice V).symm (pt i.val)=I.input i:=by
    apply (A.slice V).injective
    rw [(A.slice V).apply_symm_apply]
    exact (I.correct i).symm
  have p:=A.parity_of_fit V M P (pt i.val) h
  dsimp only at p
  rw [ix,coeff,Int.cast_natCast,hv] at p
  exact congrArg ZMod.val p

end Binary57.LocalPrices
