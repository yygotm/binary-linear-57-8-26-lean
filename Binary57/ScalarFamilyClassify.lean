import Binary57.ScalarFamilyCosts
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 1900000

variable {r d:ℕ} {A:ScalarFamily r d}

inductive ScalarClaim (I:FamilyIndex A) (n b:ℕ) (bound:ℤ) : Prop
  | wrong_origin : A.side=0 → (mask16 b 0).val≠((n-2*A.h)/4)%2 → ScalarClaim I n b bound
  | base : A.budget n<(I.minCost A n b:ℤ) → ScalarClaim I n b bound
  | full (P:ScalarArchive.Price) : P.checked=true → I.priceMatches n b false P →
      A.budget n<P.ceiling → ScalarClaim I n b bound
  | low (P:ScalarArchive.Price) : P.checked=true → I.priceMatches n b true P →
      bound≤P.ceiling → ScalarClaim I n b bound

variable {C:BinaryCode 57} {D:Chart C 6 2} {M:MassModel D A.mass} {V:A.Valid} {ξ:Word 2}

theorem scalar_claim_sound (I:FamilyIndex A) (P:Fit M (A.slice V) A.side ξ)
    {j n b:ℕ} (h:D.halfMass (M.coord 0) ξ=(j:ℕ)) (hv:j=(n-2*A.h)/4)
    (c:P.coeff=mask16 b) (size:(D.group (dotHom ξ)).card=n)
    (budget:(∑ x∈Finset.univ.erase (0:Word 6),D.loss (M.coord x) ξ)=A.budget n)
    (bound:ℤ) (claim:ScalarClaim I n b bound) :
    bound≤∑ x∈Finset.univ.erase (0:Word 6),
      if 4≤A.mass x then 0 else D.loss (M.coord x) ξ := by
  rcases claim with ⟨s,wrong⟩|⟨lt⟩|⟨cert,check,p,lt⟩|⟨cert,check,p,lb⟩
  · have e:=P.even_coeff 0
    have z:(A.slice V) (0,A.side)=0:=by
      rw [s,show ((0:Word 5),(0:F))=0 from rfl,map_zero]
    rw [z,P.half_zero,h,c,Int.cast_natCast] at e
    have eval (u:Word 16):poly u 0=u 0 := by
      rw [poly_expand,high_zero]
      simp [dot]
    rw [eval,hv] at e
    exact (wrong ((congrArg ZMod.val e.symm).trans (ZMod.val_natCast 2 _))).elim
  · have got:=family_base_bound I P h hv c
    rw [budget] at got
    omega
  · have got:=family_price_bound I P h hv c size cert false check p
    simp only [Bool.false_and,Bool.false_eq_true,ite_false,budget] at got
    omega
  · have got:=family_price_bound I P h hv c size cert true check p
    apply lb.trans
    simpa only [Bool.true_and,decide_eq_true_eq] using got

theorem cert_member (ps:Array ScalarArchive.Price) (k:Fin ps.size)
    (all:ps.toList.all ScalarArchive.Price.checked=true) : ps[k].checked=true := by
  apply List.all_eq_true.mp all
  have e:ps[k]=ps.toList[k.val]'(by simpa using k.isLt) := by simp
  rw [e]
  exact List.getElem_mem _

theorem fit_bits (I:FamilyIndex A) (i:Fin 63)
    (P:Fin 3→Word 6→ℤ) (J:Fin 3→ℤ)
    (even:(A.mass (point i):F)=0)
    (orient:∀ g,P g (point i)=J g ∨ P g (point i)=A.mass (point i)-J g) :
    ∀ g,(P g (point i):F)=(J g:F) := by
  intro g
  rcases orient g with h|h
  · rw [h]
  · rw [h,Int.cast_sub,even,zero_sub]
    exact (by decide : ∀ x:F,-x=x) _

end Binary57.LocalPrices
