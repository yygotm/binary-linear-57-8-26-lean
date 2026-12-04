import Binary57.FiveRankFourStats
import Binary57.MassModel
namespace Binary57.FiveRankFour
open Binary58 BinaryBasics CodeArithmetic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:MassModel D v)
noncomputable def parity (ξ:Word 2) (x:Word 6):F := ((D.halfMass (M.coord x) ξ):F)
noncomputable def hits (ξ:Word 2) := Finset.univ.filter (fun x=>v x=4 ∧
  (D.halfMass (M.coord x) ξ=0 ∨ D.halfMass (M.coord x) ξ=4))

theorem scalar_fit (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C)) (ub:delta C≠128)
    (org:D.layerMass 0= -2) (ξ:Word 2) (nx:ξ≠0)
    (n:(D.group (dotHom ξ)).card=20 ∨ (D.group (dotHom ξ)).card=16) :
    (∀ x,v x=4→parity M ξ x=0) ∧
      (Finset.univ.filter (fun x=>v x=2 ∧ parity M ξ x=1)).card=
        (if (D.group (dotHom ξ)).card=20 then 0 else 15) := by
  have zero (x:Word 6) (xn:x≠0) (h:v x=0) : parity M ξ x=0 := by
    have bounds:=D.half_bounds hd ev (M.coord x) (fun e=>xn (M.coord.map_eq_zero_iff.mp e)) ξ
    rw [M.off x xn,h] at bounds
    unfold parity
    rw [show D.halfMass (M.coord x) ξ=0 by omega,Int.cast_zero]
  obtain ⟨c,f⟩:=reduced_form (parity M ξ) (M.parity_degree ev ξ nx) zero
  have origin:=M.parity_origin hk ev ub ξ nx
  rw [org] at origin
  have bud:=M.loss_total hk ev hi ub ξ nx
  dsimp only at bud
  have sq:(∑ x∈Finset.univ.erase (0:Word 6),(v x)^2)=268:=by
    have h:=Finset.sum_erase_add (s:=Finset.univ) (fun x:Word 6=>(v x)^2) (Finset.mem_univ 0)
    rw [model_square,show v 0=0 by decide,zero_pow (by decide : 2≠0),add_zero] at h
    exact h
  rw [sq] at bud
  have bnd:lowerMass c≤∑ x∈Finset.univ.erase 0,D.loss (M.coord x) ξ := by
    let price (x:Word 6):ℤ:=if v x=2 then ((dot (reducedFeat x) c).val:ℤ) else
      if v x=4 then 3*((dot (reducedFeat x) c).val:ℤ) else 0
    change (∑ x:Word 6,price x)≤_
    have shift:=Finset.sum_erase_add (s:=Finset.univ) price (Finset.mem_univ (0:Word 6))
    have p0:price 0=0:=by simp [price,show v 0=0 by decide]
    rw [p0,add_zero] at shift
    rw [←shift]
    apply Finset.sum_le_sum; intro x hx
    have xn: x≠0 := (Finset.mem_erase.mp hx).1
    have y:=M.off x xn
    have en:(2:ℤ)∣D.layerMass (M.coord x):=by rw [y]; rcases model_range x with a|a|a <;> rw [a] <;> decide
    change (if v x=2 then ((dot (reducedFeat x) c).val:ℤ) else if v x=4 then 3*((dot (reducedFeat x) c).val:ℤ) else 0)≤_
    rw [←f x]
    rcases Binary60.Low.bitCases (parity M ξ x) with bit|bit
    · have b:=D.half_bounds hd ev _ (fun e=>xn (M.coord.map_eq_zero_iff.mp e)) ξ
      have l:0≤D.loss (M.coord x) ξ:=mul_nonneg b.1 (sub_nonneg.mpr b.2)
      simp only [bit,ZMod.val_zero,Nat.cast_zero,mul_zero,ite_self]; exact l
    · have l:=D.odd_half_loss hd ev (fun e=>xn (M.coord.map_eq_zero_iff.mp e)) ξ en bit
      rw [y] at l
      simp only [bit,ZMod.val_one,Nat.cast_one]
      rcases model_range x with a|a|a
      · have nb:=zero x xn a; rw [bit] at nb; exact (one_ne_zero nb).elim
      · rw [a]; norm_num; omega
      · rw [a]; norm_num; omega
  rcases n with a|a
  · rw [a] at bud origin ⊢
    have v0:D.halfMass (M.coord 0) ξ=4:=by omega
    have q0 : dot (reducedFeat 0) c=0 := by
      rw [←f,parity,v0]; decide
    have cb:=reduced_low0 c q0 (by omega)
    have all (x:Word 6):parity M ξ x=0:=by rw [f,cb]; simp [dot]
    simp [all,zero_ne_one]
  · rw [a] at bud origin ⊢
    have v0:D.halfMass (M.coord 0) ξ=3:=by omega
    have q0:dot (reducedFeat 0) c=1:=by rw [←f,parity,v0]; decide
    have h:lowerMass c≤19:=by omega
    simp only [f]
    exact ⟨reduced_low1 c q0 h,reduced_cost1 c q0 h⟩
end Binary57.FiveRankFour
