import Binary57.EvenLossExcess
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart
open Fifteen36 (Record qPoint)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1650000

def evenLineBase (v:Word 6→ℤ) (S:(Word 5×F)≃ₗ[F] Word 6) (b:Word 16) (x:Word 5):ℤ :=
   twoFour (v (S (x,1)))*((poly b x).val:ℤ)

variable {C:BinaryCode 57} {D:Chart C 6 2} {v:Word 6→ℤ} {M:MassModel D v} {S:(Word 5×F)≃ₗ[F] Word 6}

noncomputable def evenExcess (M:MassModel D v) (S:(Word 5×F)≃ₗ[F] Word 6)
    (b:Word 16) (x:Word 5) (ξ:Word 2):ℤ:=
    D.loss (M.coord (S (x,1))) ξ-evenLineBase v S b x

theorem excess_nonneg {ξ:Word 2} (A:Fit M S 1 ξ) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (x:Word 5) (nz:S (x,1)≠0) (lo:v (S (x,1))≤4) (par:2∣v (S (x,1))) :
    0≤evenExcess M S A.coeff x ξ := by
  have h:=(even_base (M:=M) hd ev _ nz lo ξ).1
  rw [normalized_bit A x par] at h
  exact sub_nonneg.mpr h

theorem seven_price {ξ:Word 2} (A:Fit M S 1 ξ) (n:ℕ) (size:(D.group (dotHom ξ)).card=n)
    (rows:Fin 31→ScalarRow) (R:Record) (total base budget:ℤ)
    (lb:budget<base ∧ total≤base ∨ scalarOK R.table rows (n:ℤ) R.char (total-base))
    (hg:∀ i:Fin 31,((rows i).height:ℤ)=v (S (qPoint i,0)))
    (par:∀ i:Fin 31,(rows i).parity=(high A.coeff (qPoint i)+(D.halfMass (M.coord 0) ξ:F)).val)
    (min0:∀ i,(rows i).minimum=0) (charged:∀ i,(rows i).charged=true)
    (base_eq:base=∑ x:Word 5,evenLineBase v S A.coeff x)
    (budget_eq:(∑ y∈Finset.univ.erase 0,D.loss (M.coord y) ξ)=budget)
    (non:∀ y:Word 5,0≤evenExcess M S A.coeff y ξ)
    (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) :
    total+∑ x:Word 5,evenExcess M S A.coeff x ξ ≤ budget := by
  have ep := split_loss S (fun x=>D.loss (M.coord x) ξ)
  rw [budget_eq] at ep
  have e: (∑ x:Word 5,evenExcess M S A.coeff x ξ)=
      (∑ x:Word 5,D.loss (M.coord (S (x,1))) ξ)-base := by
    unfold evenExcess; rw [Finset.sum_sub_distrib,base_eq]
  rcases lb with ⟨b,_⟩|lb
  · have pos:0≤∑ x:Word 5,evenExcess M S A.coeff x ξ :=
      Finset.sum_nonneg (fun x _=>non x)
    have k (x:Word 5) (mx:x∈Finset.univ.erase 0):0≤D.loss (M.coord (S (x,0))) ξ := by
      have nz:S (x,0)≠0:=fun h=>(Finset.mem_erase.mp mx).1
        (congrArg Prod.fst (S.map_eq_zero_iff.mp h))
      have a:=D.half_bounds hd ev _ (M.coord.map_ne_zero_iff.mpr nz) ξ
      exact mul_nonneg a.1 (sub_nonneg.mpr a.2)
    have s:=Finset.sum_nonneg k
    rw [e] at pos; omega
  · have b:=linear_slice_price A n size rows R (total-base) lb hg par min0 charged
    rw [e]; omega
end Binary57.LocalPrices
