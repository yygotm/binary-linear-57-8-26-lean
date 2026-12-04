import Binary57.ScalarFamilyJoint
import Binary57.ScalarProfiles
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart PairNormal Marks JointCheck
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2350000

variable {r d:ℕ} {A:ScalarFamily r d} {C:BinaryCode 57} {D:Chart C 6 2}

structure RealizedProfile (M:MassModel D A.mass) (V:A.Valid) (I:FamilyIndex A)
    (perm:Equiv.Perm (Fin 3)) (n:Fin 3→ℕ) (roots:Fin 3→Fin 3) (lower:Fin 3→ℕ→ℤ) where
  b:Fin 3→ℕ
  fit:∀ g:Fin 3,Fit M (A.slice V) A.side (threeDirections (perm g))
  mem:∀ g,b g∈A.masks
  coeff:∀ g,(fit g).coeff=mask16 (b g)
  bits:∀ g i,((fit g).half (point i):F).val=I.parity A (n g) (b g) i.succ
  compatible:Compatible I n b
  scalarBound:∀ g,lower g (b g)≤A.budget (n g)
  totalBound:(∑ g:Fin 3,lower g (b g))+highTotal I n b roots≤profileBudget A n

theorem realized_fixed_profile (M:MassModel D A.mass) (V:A.Valid) (I:FamilyIndex A)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=2*A.h+1) (large:9≤D.nConst) (cap:∀ x:C,wt x.val≤42)
    (q:∀ i:Fin 63,D.qBase (M.coord (point i))=A.bit i.succ)
    (perm:Equiv.Perm (Fin 3)) (n:Fin 3→ℕ)
    (sizes:∀ g,(D.group (dotHom (threeDirections (perm g)))).card=n g)
    (lo:∀ g,2*A.h≤n g) (roots:Fin 3→Fin 3)
    (known:∀ g,(n g:ℤ)+4*(roots g).val=29-(D.nConst:ℤ))
    (lower:Fin 3→ℕ→ℤ)
    (classification:∀ g b,b∈A.masks→ScalarClaim I (n g) b (lower g b)) :
    Nonempty (RealizedProfile M V I perm n roots lower) := by
  obtain ⟨rel,relq,relp⟩:=actual_roots D hk hd ev hf hi br hr empty large perm n sizes roots known
  have ne (g:Fin 3):threeDirections (perm g)≠0:=
    (by decide : ∀ g:Fin 3,threeDirections g≠0) _
  choose P b hb coeff using fun g=>A.actual_fit V M hk hd ev hi (by omega) (threeDirections (perm g)) (ne g)
  have h (g:Fin 3):D.halfMass (M.coord 0) (threeDirections (perm g))=((n g-2*A.h)/4:ℕ):=
    A.origin_half M hk ev (by omega) m _ (ne g) (n g) (lo g) (sizes g)
  have bits (g:Fin 3) (i:Fin 63):((P g).half (point i):F).val=I.parity A (n g) (b g) i.succ:=
    I.parity_fit A M V (P g) (h g) rfl (b g) (coeff g) i.succ
  obtain ⟨compatible,high⟩:=actual_family_high M V I hk hd ev hf hi br hr empty m cap q roots rel relq relp perm n b P bits
  let allCost (g:Fin 3):ℤ:=∑ x∈Finset.univ.erase (0:Word 6),D.loss (M.coord x) (threeDirections (perm g))
  let lowCost (g:Fin 3):ℤ:=∑ x∈Finset.univ.erase (0:Word 6),
    if 4≤A.mass x then 0 else D.loss (M.coord x) (threeDirections (perm g))
  let highCost (g:Fin 3):ℤ:=∑ x∈Finset.univ.erase (0:Word 6),
    if 4≤A.mass x then D.loss (M.coord x) (threeDirections (perm g)) else 0
  have B (g:Fin 3):allCost g=A.budget (n g):=
    A.budget_eq M hk ev hi (by omega) (threeDirections (perm g)) (ne g) (n g) (sizes g)
  have lb (g:Fin 3):lower g (b g)≤lowCost g:=
    scalar_claim_sound I (P g) (h g) rfl (coeff g) (sizes g) (B g) _ (classification g (b g) (hb g))
  have hs (g:Fin 3):0≤highCost g:=by
    unfold highCost
    apply Finset.sum_nonneg
    intro x hx
    split
    · have b:=D.half_bounds hd ev (M.coord x) (M.coord.map_ne_zero_iff.mpr (Finset.mem_erase.mp hx).1)
        (threeDirections (perm g))
      exact mul_nonneg b.1 (sub_nonneg.mpr b.2)
    · exact le_rfl
  have splitCost (g:Fin 3):lowCost g+highCost g=allCost g:=by
    unfold lowCost highCost allCost
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _=>by split_ifs <;> simp)
  have ok (g:Fin 3):lower g (b g)≤A.budget (n g):=by
    have a:=lb g
    have e:=hs g
    have w:lowCost g+highCost g=A.budget (n g):=(splitCost g).trans (B g)
    omega
  have l:=Finset.sum_le_sum (s:=Finset.univ) (fun g _=>lb g)
  have t:profileBudget A n=(∑ g:Fin 3,lowCost g)+(∑ g:Fin 3,highCost g):=by
    unfold profileBudget
    simp only [←B,←splitCost,Finset.sum_add_distrib]
  change highTotal I n b roots≤∑ g:Fin 3,highCost g at high
  refine ⟨⟨b,P,hb,coeff,bits,compatible,ok,?_⟩⟩
  omega

theorem no_fixed_profile (M:MassModel D A.mass) (V:A.Valid) (I:FamilyIndex A)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=2*A.h+1) (large:9≤D.nConst) (cap:∀ x:C,wt x.val≤42)
    (q:∀ i:Fin 63,D.qBase (M.coord (point i))=A.bit i.succ)
    (perm:Equiv.Perm (Fin 3)) (n:Fin 3→ℕ)
    (sizes:∀ g,(D.group (dotHom (threeDirections (perm g)))).card=n g)
    (lo:∀ g,2*A.h≤n g) (roots:Fin 3→Fin 3)
    (known:∀ g,(n g:ℤ)+4*(roots g).val=29-(D.nConst:ℤ))
    (lower:Fin 3→ℕ→ℤ)
    (classification:∀ g b,b∈A.masks→ScalarClaim I (n g) b (lower g b))
    (reject:∀ b:Fin 3→ℕ,(∀ g,b g∈A.masks)→Compatible I n b→
      (∀ g,lower g (b g)≤A.budget (n g))→
      profileBudget A n<(∑ g:Fin 3,lower g (b g))+highTotal I n b roots) : False := by
  obtain ⟨H⟩:=realized_fixed_profile M V I hk hd ev hf hi br hr empty m large cap q
    perm n sizes lo roots known lower classification
  exact (not_lt_of_ge H.totalBound) (reject H.b H.mem H.compatible H.scalarBound)

end Binary57.LocalPrices
