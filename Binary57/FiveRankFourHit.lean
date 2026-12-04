import Binary57.FiveRankFourFit
namespace Binary57.FiveRankFour
open Binary58 BinaryBasics CodeArithmetic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:MassModel D v)

theorem hit_count (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C)) (ub:delta C≠128)
    (org:D.layerMass 0= -2) (ξ:Word 2) (nx:ξ≠0)
    (n:(D.group (dotHom ξ)).card=20 ∨ (D.group (dotHom ξ)).card=16) :
    (hits M ξ).card=if (D.group (dotHom ξ)).card=20 then 4 else 6 := by
  obtain ⟨high,low⟩:=scalar_fit M hk hd ev hi ub org ξ nx n
  let S:=Finset.univ.filter (fun x:Word 6=>v x=2)
  let T:=Finset.univ.filter (fun x:Word 6=>v x=2 ∧ parity M ξ x=1)
  let U:=hits M ξ
  have row (x:Word 6) (ne:x≠0) :
      (D.signedGroup (dotHom ξ) (M.coord x))^2=
      (if x∈S then 16 else 0)-(if x∈T then 16 else 0)+(if x∈U then 64 else 0) := by
    have sign:=D.scalar_signal hk ev ub (M.coord x) ξ nx
    have bd:=D.half_bounds hd ev (M.coord x) (fun e=>ne (M.coord.map_eq_zero_iff.mp e)) ξ
    rw [M.off x ne] at sign bd
    let j:=D.halfMass (M.coord x) ξ
    have pe:parity M ξ x=(j:F):=rfl
    have odd (o:parity M ξ x=1):j%2=1 := by
      have h:(j:F)=((1:ℤ):F):=pe.symm.trans o
      exact (ZMod.intCast_eq_intCast_iff' j 1 2).mp h
    have even (o:parity M ξ x=0):j%2=0 := by
      have h:(j:F)=((0:ℤ):F):=pe.symm.trans o
      exact (ZMod.intCast_eq_intCast_iff' j 0 2).mp h
    rw [sign]
    rcases model_range x with h|h|h
    · have q:j=0:=by omega
      change (4*j-2*v x)^2=_
      simp [S,T,U,h,hits,q]
    · change (4*j-2*v x)^2=_
      rcases Binary60.Low.bitCases (parity M ξ x) with p|p
      · have z:=even p
        rcases (show j=0 ∨ j=2 by omega) with r|r <;>
          norm_num [h,r,p,S,T,U,hits]
      · have r:j=1:=by have :=odd p; omega
        norm_num [h,r,p,S,T,U,hits]
    · have z:=even (high x h)
      change (4*j-2*v x)^2=_
      rcases (show j=0 ∨ j=2 ∨ j=4 by omega) with r|r|r <;>
        norm_num [h,r,S,T,U,hits,show D.halfMass (M.coord x) ξ=j from rfl]
  have sum:=Finset.sum_congr (s₁:=Finset.univ.erase (0:Word 6)) rfl
    (fun x hx=>row x (Finset.mem_erase.mp hx).1)
  have h0 (X:Finset (Word 6)) (c:ℤ) (no:(0:Word 6)∉X):
      (∑ x∈Finset.univ.erase 0,if x∈X then c else 0)=c*(X.card:ℤ) := by
    have h:=Finset.sum_erase_add (s:=Finset.univ) (fun x:Word 6=>if x∈X then c else 0) (Finset.mem_univ 0)
    rw [if_neg no,add_zero] at h
    rw [h]; simp [mul_comm]
  have z0:v 0=0:=by decide
  have sn:(0:Word 6)∉S:=by simp [S,z0]
  have tn:(0:Word 6)∉T:=by simp [T,z0]
  have un:(0:Word 6)∉U:=by simp [U,hits,z0]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,h0 S 16 sn,h0 T 16 tn,h0 U 64 un,
    M.group_energy hi ξ] at sum
  have s39:S.card=39:=model_two_count
  change T.card=_ at low
  change U.card=_
  rw [s39] at sum
  rcases n with a|a <;> rw [a] at sum low ⊢ <;> norm_num at sum low ⊢ <;> rw [low] at sum <;> norm_num at sum <;> omega
end Binary57.FiveRankFour
