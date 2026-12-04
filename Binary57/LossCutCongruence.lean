import Binary57.MassModel
import Binary57.SquaredScalarWalsh
namespace Binary57.Chart.MassModel
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
variable {C:BinaryCode 57} {D:Chart C 6 2} {v:Word 6→ℤ} (M:MassModel D v)

 
theorem loss_cut_congruence (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (ub:delta C≠128) (ξ:Word 2) (nx:ξ≠0) (even:2∣(D.group (dotHom ξ)).card)
    (p:Word 6→+F) :
    (∑ x:Word 6,if p x=1 then (v x)^2 else 0)/4 ≡
    (∑ x:Word 6,if p x=1 then D.loss (M.coord x) ξ else 0) [ZMOD 4] := by
  let l:=dotHom ξ
  let U(x:Word 6):ℤ:=(D.signedGroup l (M.coord x))^2
  let p' := p.comp M.coord.symm.toLinearMap.toAddMonoidHom
  obtain ⟨a,ha⟩:=D.squared_signal_mod l even 0
  obtain ⟨b,hb⟩:=D.squared_signal_mod l even p'
  have total:(∑ x:Word 6,U x)=128*a:=by
    change (∑ x:Word 6,(D.signedGroup l (M.coord x))^2)=_
    have eq:=Equiv.sum_comp M.coord.toEquiv (fun x=>(D.signedGroup l x)^2)
    change (∑ x:Word 6,(D.signedGroup l (M.coord x))^2)=_ at eq
    rw [eq]; simpa only [AddMonoidHom.zero_apply,show sign (0:F)=1 by decide,mul_one] using ha
  have chr:(∑ x:Word 6,U x*sign (p x))=128*b:=by
    rw [←Equiv.sum_comp M.coord.toEquiv (fun x=>(D.signedGroup l x)^2*sign (p' x))] at hb
    change (∑ x:Word 6,U x*sign (p (M.coord.symm (M.coord x))))=_ at hb
    simpa only [M.coord.symm_apply_apply] using hb
  have e (x:Word 6):2*(if p x=1 then U x else 0)=U x-U x*sign (p x):=by
    rcases Binary60.Low.bitCases (p x) with h|h <;> simp [h,sign] <;> ring
  have s:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>e x)
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,total,chr] at s
  have lin (x:Word 6):
      (if p x=1 then U x else 0)=4*(if p x=1 then (v x)^2 else 0)-
        16*(if p x=1 then D.loss (M.coord x) ξ else 0) := by
    by_cases hx:p x=1
    · have ne:x≠0:=fun z=>by rw [z,map_zero] at hx; exact zero_ne_one hx
      simp only [hx,ite_true]
      have r:=D.scalar_signal hk ev ub (M.coord x) ξ nx
      dsimp only [U,l]
      rw [r,←M.off x ne]
      unfold loss
      ring
    · simp [hx]
  have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>lin x)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum] at h
  change (∑ x:Word 6,if p x=1 then U x else 0)=_ at h
  change (_/4)%4=_%4
  omega
end Binary57.Chart.MassModel
