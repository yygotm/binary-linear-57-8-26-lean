import Binary57.ScalarArchive
import Binary57.ScalarFit
namespace Binary57.LocalPrices.ScalarArchive
open Binary58 BinaryBasics CodeArithmetic Chart PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1650000

variable {C:BinaryCode 57} {D:Chart C 6 2} {v:Word 6→ℤ} {M:MassModel D v}
variable {S:(Word 5×F)≃ₗ[F] Word 6} {e:F} {ξ:Word 2}

 

theorem apply_price (A:Price) (P:Fit M S e ξ) (ok:A.checked=true)
    (mass:∀ i:Fin 63,(A.height i:ℤ)=v (point i))
    (parity:∀ i:Fin 63,(P.half (point i):F).val=A.parity i)
    (n:A.origin=(D.group (dotHom ξ)).card) :
    A.ceiling ≤ ∑ x∈Finset.univ.erase (0:Word 6),
      if A.lowOnly && decide (4≤v x) then 0 else D.loss (M.coord x) ξ := by
  let j (i:Fin 63):ℕ:=(P.half (point i)).toNat
  have jz (i:Fin 63):(j i:ℤ)=P.half (point i):=
    Int.toNat_of_nonneg (P.nonnegative (point i) (point_ne i)).1
  have jle (i:Fin 63):j i≤A.height i:=by
    have h:=(P.nonnegative (point i) (point_ne i)).2
    rw [←jz,←mass] at h
    exact_mod_cast h
  have legal (i:Fin 63):(A.rows i).admits (j i):=by
    refine ⟨jle i,?_,Nat.zero_le _,?_⟩
    · change (j i)%2=A.parity i
      rw [←parity,←jz,Int.cast_natCast,ZMod.val_natCast]
    · change j i+0≤A.height i
      simpa only [add_zero] using jle i
  have W (k:Fin A.multipliers.length):
      let z:ℤ:=(A.origin:ℤ)+∑ i,A.phase k i*(A.rows i).signal (j i)
      0≤z ∧ z≤64 := by
    let d:=dotHom (pt (A.multipliers.get k).1.val)
    have h:=P.walsh d
    dsimp only at h ⊢
    rw [←n,←sum_nonzero (fun x=>sign (d x)*(4*P.half x-2*v x))] at h
    have same (i:Fin 63):A.phase k i*(A.rows i).signal (j i)=
        sign (d (point i))*(4*P.half (point i)-2*v (point i)):=by
      unfold Price.phase ScalarRow.signal
      rw [char_sign,jz]
      change sign (dot (pt (A.multipliers.get k).1.val) (point i))*
        (4*P.half (point i)-2*(A.height i:ℤ))=_
      rw [mass,dot_comm]; rfl
    simp only [same]
    exact h
  have lower:=read_price A ok j legal W
  rw [←sum_nonzero (fun x=>if A.lowOnly && decide (4≤v x) then 0 else D.loss (M.coord x) ξ)]
  have cost (i:Fin 63):(A.rows i).cost (j i)=
      if A.lowOnly && decide (4≤v (point i)) then 0 else D.loss (M.coord (point i)) ξ:=by
    have l:=P.loss_eq (point i) (point_ne i)
    unfold ScalarRow.cost Price.rows
    rw [jz,mass,l]
    have cmp:decide (A.height i<4)= !(decide (4≤v (point i))) := by
      cases b:decide (4≤v (point i))
      · have t:¬ (4≤v (point i)):=of_decide_eq_false b
        rw [←mass] at t
        have p:A.height i<4:=by omega
        simp only [p,decide_true,Bool.not_false]
      · have t:4≤v (point i):=of_decide_eq_true b
        rw [←mass] at t
        have p:¬A.height i<4:=by omega
        simp only [p,decide_false,Bool.not_true]
    simp only [cmp]
    cases A.lowOnly <;> cases decide (4≤v (point i)) <;> rfl
  simpa only [cost] using lower

end Binary57.LocalPrices.ScalarArchive
