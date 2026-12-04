import Binary57.ScalarFamilyJoint
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart PairNormal Marks JointCheck
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {r d:ℕ} {A:ScalarFamily r d}

def highParityCount (I:FamilyIndex A) (n b:Fin 3→ℕ) (i:Fin 63):Fin 4 :=
  ⟨if A.height i.succ%2=0 then ∑ g:Fin 3,I.parity A (n g) (b g) i.succ else 0,by
    split
    · rw [Fin.sum_univ_three]
      have low (g:Fin 3):I.parity A (n g) (b g) i.succ<2:=by
        unfold FamilyIndex.parity
        exact ZMod.val_lt _
      have a:=low 0
      have b:=low 1
      have c:=low 2
      omega
    · decide⟩

def highRow (A:ScalarFamily r d) (roots:Fin 3→Fin 3) (p:Fin 63) (h:Fin 4):ℤ :=
  if A.height p.succ<4 then 0 else cutLower (2*A.h+1) (A.height p.succ) (A.bit p.succ).val h.val roots

def cachedHigh (I:FamilyIndex A) (n b:Fin 3→ℕ) (R:Fin 63→Fin 4→ℤ):ℤ :=
  ∑ p:Fin 63,R p (highParityCount I n b p)

theorem cached_high_eq (I:FamilyIndex A) (n b:Fin 3→ℕ) (roots:Fin 3→Fin 3) (R:Fin 63→Fin 4→ℤ)
    (check:∀ p h,R p h=highRow A roots p h):
    cachedHigh I n b R=highTotal I n b roots:=by
  unfold cachedHigh highTotal
  apply Finset.sum_congr rfl
  intro p _
  rw [check]
  rfl

end Binary57.LocalPrices
