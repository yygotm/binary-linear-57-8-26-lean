import Binary57.ScalarFamilyIndex
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1850000

variable {C:BinaryCode 57} {D:Chart C 6 2} {r d:ℕ} {A:ScalarFamily r d}
variable {M:MassModel D A.mass} {V:A.Valid} {ξ:Word 2}

theorem arithmetic_loss_floor {v j:ℤ} (lo:0≤j) (up:j≤v) (hj:j%2=1) (hv:v%2=0) :
    v-1≤j*(v-j) := by
  have a:0≤j-1:=by omega
  have b:0≤v-j-1:=by omega
  nlinarith only [mul_nonneg a b]

theorem family_base_bound (I:FamilyIndex A) (P:Fit M (A.slice V) A.side ξ)
    {j n b:ℕ} (h:D.halfMass (M.coord 0) ξ=(j:ℕ)) (hv:j=(n-2*A.h)/4)
    (c:P.coeff=mask16 b) :
    (I.minCost A n b:ℤ)≤∑ x∈Finset.univ.erase (0:Word 6),D.loss (M.coord x) ξ := by
  unfold FamilyIndex.minCost
  rw [←sum_nonzero (fun x=>D.loss (M.coord x) ξ),List.sum_ofFn,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  let v:=A.height i.succ
  let t:=P.half (point i)
  have vEq : (v:ℤ)=A.mass (point i):=(A.mass_point i).symm
  have f:=P.nonnegative (point i) (point_ne i)
  change 0≤t ∧ t≤A.mass (point i) at f
  rw [←vEq] at f
  have hbit : (t:F).val=I.parity A n b i.succ := by
    have eq:pt i.succ.val=point i := rfl
    have b:=I.parity_fit A M V P h hv b c i.succ
    rw [eq] at b
    exact b
  have lb : I.parity A n b i.succ≤1:=hbit ▸ Nat.le_of_lt_succ (ZMod.val_lt _)
  have tt:((I.parity A n b i.succ:ℕ):ℤ)=t%2:=hbit ▸ ZMod.val_intCast t
  rw [←P.loss_eq _ (point_ne i),←vEq]
  unfold FamilyIndex.base
  change ((if v%2=0 then (v-1)*I.parity A n b i.succ else 0:ℕ):ℤ)≤t*(v-t)
  by_cases e:v%2=0
  · rw [if_pos e]
    rcases (show I.parity A n b i.succ=0 ∨ I.parity A n b i.succ=1 by omega) with z|o
    · rw [z,mul_zero,Nat.cast_zero]
      exact mul_nonneg f.1 (sub_nonneg.mpr f.2)
    · rw [o,mul_one,Nat.cast_sub (by omega : 1≤v),Nat.cast_one]
      exact arithmetic_loss_floor f.1 f.2 (by omega) (by omega)
  · rw [if_neg e,Nat.cast_zero]
    exact mul_nonneg f.1 (sub_nonneg.mpr f.2)

def FamilyIndex.priceMatches (I:FamilyIndex A) (n b:ℕ) (low:Bool)
    (p:ScalarArchive.Price) : Prop :=
  p.origin=n ∧ p.coefficients=b ∧ p.lowOnly=low ∧
    (∀ i:Fin 63,p.height i=A.height i.succ ∧ p.parity i=I.parity A n b i.succ)

instance (I:FamilyIndex A) (n b:ℕ) (low:Bool) (p:ScalarArchive.Price) :
    Decidable (I.priceMatches n b low p) := by unfold FamilyIndex.priceMatches; infer_instance

theorem family_price_bound (I:FamilyIndex A) (P:Fit M (A.slice V) A.side ξ)
    {j n b:ℕ} (h:D.halfMass (M.coord 0) ξ=(j:ℕ)) (hv:j=(n-2*A.h)/4)
    (c:P.coeff=mask16 b) (size:(D.group (dotHom ξ)).card=n)
    (p:ScalarArchive.Price) (low:Bool) (check:p.checked=true)
    (match':I.priceMatches n b low p) :
    p.ceiling≤∑ x∈Finset.univ.erase (0:Word 6),
      if low && decide (4≤A.mass x) then 0 else D.loss (M.coord x) ξ := by
  obtain ⟨origin,_,charge,rows⟩:=match'
  rw [←charge]
  apply ScalarArchive.apply_price p P check
  · intro i
    rw [(rows i).1,A.mass_point i]
  · intro i
    have eq:pt i.succ.val=point i := rfl
    have b:=I.parity_fit A M V P h hv b c i.succ
    rw [eq] at b
    exact b.trans (rows i).2.symm
  · exact origin.trans size.symm

end Binary57.LocalPrices
