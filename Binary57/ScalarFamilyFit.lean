import Binary57.ScalarFamily
import Binary57.ScalarArchiveApply
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart Marks PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r d:ℕ} (A:ScalarFamily r d) (V:A.Valid)
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:MassModel D A.mass)

theorem ScalarFamily.actual_fit (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C)) (ub:delta C≠128)
    (ξ:Word 2) (ne:ξ≠0) :
    ∃ (P:Fit M (A.slice V) A.side ξ) (b:ℕ),b∈A.masks ∧ P.coeff=mask16 b := by
  obtain ⟨P⟩:=fit M hk hd ev hi ub (A.slice V) A.side ξ ne
    (fun x _=>V.parityEven x) (fun x hx=>V.parityOdd x hx)
  have z (i:Fin r):poly P.coeff (A.zeroRows i)=0:=by
    rw [←P.even_coeff]
    have b:=P.nonnegative _ (V.zero i).1
    have e: P.half (A.slice V (A.zeroRows i,A.side))=0:=by
      rw [(V.zero i).2] at b
      exact le_antisymm b.2 b.1
    rw [e,Int.cast_zero]
  obtain ⟨b,mem,q⟩:=A.coeff_exists V _ z
  exact ⟨P,b,mem,q⟩

theorem ScalarFamily.origin_half (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128)
    (m:D.nConst=2*A.h+1) (ξ:Word 2) (ne:ξ≠0)
    (n:ℕ) (lo:2*A.h≤n) (sz:(D.group (dotHom ξ)).card=n) :
    D.halfMass (M.coord 0) ξ=((n-2*A.h)/4:ℕ) := by
  have zero:D.layerMass 0= -(A.h:ℤ):=by
    have p:=D.heights_plane hk ev ub 0
    change 2*D.layerMass 0=_ at p
    rw [show D.qBase 0=0 by simp [qBase,halfBit],show D.aConst 0=0 by simp [aConst],m] at p
    simp only [ZMod.val_zero,Nat.cast_zero] at p
    push_cast at p
    omega
  have q:=M.parity_origin hk ev ub ξ ne
  rw [zero,sz] at q
  omega

 

theorem ScalarFamily.parity_of_fit (P:Fit M (A.slice V) A.side ξ)
    (x:Word 6) {j:ℤ} (v:D.halfMass (M.coord 0) ξ=j) :
    let y:=(A.slice V).symm x
    (P.half x:F)=if y.2=A.side then poly P.coeff y.1 else
      high P.coeff y.1+(if A.side=1 then (j:F) else 0) := by
  let y:=(A.slice V).symm x
  have eq:A.slice V y=x:=(A.slice V).apply_symm_apply x
  dsimp only
  change (P.half x:F)=if y.2=A.side then poly P.coeff y.1 else
    high P.coeff y.1+(if A.side=1 then (j:F) else 0)
  by_cases z:y.2=A.side
  · rw [if_pos z]
    have h:(y.1,A.side)=y:=Prod.ext rfl z.symm
    have hx:A.slice V (y.1,A.side)=x:=(congrArg (A.slice V) h).trans eq
    have p:=P.even_coeff y.1
    rwa [hx] at p
  · rw [if_neg z]
    have t:y.2=A.side+1:=(by decide : ∀ a b:F,a≠b→a=b+1) _ _ z
    have h:(y.1,A.side+1)=y:=Prod.ext rfl t.symm
    have hx:A.slice V (y.1,A.side+1)=x:=(congrArg (A.slice V) h).trans eq
    have p:=P.odd_coeff y.1
    rwa [hx,v] at p

end Binary57.LocalPrices
