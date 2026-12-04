import Binary57.ScalarFamilyProfile
import Binary57.ScalarFamilyGeometry
import Binary57.ScalarXor
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart PairNormal Marks JointCheck
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 1700000

variable {r d:ℕ} {A:ScalarFamily r d} {C:BinaryCode 57} {D:Chart C 6 2}

theorem no_fixed_xor_profile (M:MassModel D A.mass) (V:A.Valid) (I:FamilyIndex A)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=2*A.h+1) (large:9≤D.nConst) (cap:∀ x:C,wt x.val≤42)
    (q:∀ x:Word 6,D.qBase (M.coord x)=A.form x)
    (perm:Equiv.Perm (Fin 3)) (n:Fin 3→ℕ)
    (sizes:∀ g,(D.group (dotHom (threeDirections (perm g)))).card=n g)
    (lo:∀ g,2*A.h≤n g) (roots:Fin 3→Fin 3)
    (known:∀ g,(n g:ℤ)+4*(roots g).val=29-(D.nConst:ℤ))
    (lower:Fin 3→ℕ→ℤ)
    (classification:∀ g b,b∈A.masks→ScalarClaim I (n g) b (lower g b))
    (small:∀ b∈A.masks,b<2^16)
    (reject:∀ b:Fin 3→ℕ,(∀ g,b g∈A.masks)→b 2=(b 0)^^^(b 1)→
      (∀ g,lower g (b g)≤A.budget (n g))→
      profileBudget A n<(∑ g:Fin 3,lower g (b g))+highTotal I n b roots) : False := by
  have ptq (i:Fin 63):D.qBase (M.coord (point i))=A.bit i.succ:=by
    rw [q,ScalarFamily.form,show (⟨idx (point i),index_lt _⟩:Fin 64)=i.succ from Fin.ext (pointIndex i)]
  obtain ⟨H⟩:=realized_fixed_profile M V I hk hd ev hf hi br hr empty m large cap ptq
    perm n sizes lo roots known lower classification
  exact (not_lt_of_ge H.totalBound) (reject H.b H.mem (fit_xor M V perm H.fit H.b
    (fun g=>small _ (H.mem g)) H.coeff) H.scalarBound)

end Binary57.LocalPrices
