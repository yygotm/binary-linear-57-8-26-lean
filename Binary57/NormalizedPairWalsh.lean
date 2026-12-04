import Binary57.PairMomentWalsh
import Binary57.ScalarFit
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {C:BinaryCode 57} {D:Chart C 6 2} {v:Word 6→ℤ} {M:MassModel D v}

theorem normalized_pair_range {S e ξ} (A:Fit M S e ξ)
    (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C))
    (ub:delta C≠128) (nξ:ξ≠0) (even:2∣(D.group (dotHom ξ)).card)
    (p:Word 6→+F):
    let n:ℤ:=(D.group (dotHom ξ)).card
    let Y:ℤ:=(n*n-n)/2+∑ x∈Finset.univ.erase 0,(((4*A.half x-2*v x)^2-n)/2)*sign (p x)
    0≤Y ∧ Y≤(if p=0 then 0 else 64*(n/2)) := by
  dsimp only
  let n:ℤ:=(D.group (dotHom ξ)).card
  let c:=p.comp M.coord.symm.toLinearMap.toAddMonoidHom
  have w:=D.pair_moment_walsh hi (dotHom ξ) even c
  dsimp only at w
  have cz:c=0 ↔ p=0:=by
    constructor
    · intro e; apply AddMonoidHom.ext; intro x
      have h:=DFunLike.congr_fun e (M.coord x)
      change p (M.coord.symm (M.coord x))=0 at h
      rwa [M.coord.symm_apply_apply] at h
    · intro e; rw [show c=p.comp M.coord.symm.toLinearMap.toAddMonoidHom from rfl,e,AddMonoidHom.zero_comp]
  let f (x:Word 6) := (((D.signedGroup (dotHom ξ) x)^2-n)/2)*sign (c x)
  have b:(f 0)=(n*n-n)/2:=by
    unfold f
    have s:D.signedGroup (dotHom ξ) 0=n:=by
      simp only [Chart.signedGroup,AddMonoidHom.map_zero,show sign (0:F)=1 by decide,Finset.sum_const,nsmul_eq_mul,mul_one,n]
    rw [s,map_zero,show sign (0:F)=1 by decide,mul_one,pow_two]
  have row (x:Word 6) (nx:x∈Finset.univ.erase (0:Word 6)):
      f (M.coord x)=(((4*A.half x-2*v x)^2-n)/2)*sign (p x):=by
    have t:=D.scalar_signal hk ev ub (M.coord x) ξ nξ
    rw [M.off x (Finset.mem_erase.mp nx).1] at t
    have s:(D.signedGroup (dotHom ξ) (M.coord x))^2=(4*A.half x-2*v x)^2:=by
      rcases A.orient x with q|q <;> rw [q,t] <;> ring
    unfold f
    rw [s]
    have p_eq:c (M.coord x)=p x:=by
      change p (M.coord.symm (M.coord x))=p x
      rw [M.coord.symm_apply_apply]
    rw [p_eq]
  have sum:=Finset.sum_erase_add (s:=Finset.univ) (fun x=>f (M.coord x)) (Finset.mem_univ 0)
  have hcomp:(∑ x:Word 6,f (M.coord x))=(∑ x:Word 6,f x):=M.coord.toEquiv.sum_comp f
  rw [Finset.sum_congr rfl row,map_zero,b,hcomp,add_comm] at sum
  change 0≤(∑ x:Word 6,f x) ∧ (∑ x:Word 6,f x)≤(if c=0 then 0 else 64*(n/2)) at w
  rwa [←sum,cz] at w
end Binary57.LocalPrices
