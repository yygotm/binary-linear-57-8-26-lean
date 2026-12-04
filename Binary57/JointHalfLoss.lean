import Binary57.HalfMassDegree
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem joint_loss (z:Word 6) : D.loss z r01+D.loss z r10+D.loss z r11 =
    (D.layerMass z)^2-∑ u,(D.ht z u)^2 := by
  unfold loss layerMass halfMass
  simp only [sum_four,show dot r01 0=0 by decide,show dot r01 r01=1 by decide,
    show dot r01 r10=0 by decide,show dot r01 r11=1 by decide,show dot r10 0=0 by decide,
    show dot r10 r01=0 by decide,show dot r10 r10=1 by decide,show dot r10 r11=1 by decide,
    show dot r11 0=0 by decide,show dot r11 r01=1 by decide,show dot r11 r10=1 by decide,
    show dot r11 r11=0 by decide,zero_ne_one,ite_false,ite_true]
  ring

theorem half_bounds (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (z:Word 6) (ne:z≠0) (ξ:Word 2) :
    0≤D.halfMass z ξ ∧ D.halfMass z ξ≤D.layerMass z := by
  have pos (u:Word 2):0≤D.ht z u:=height_nonneg_word hd ev _ (fun e=>ne (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp e)))
  exact ⟨Finset.sum_nonneg (fun u _=>by split <;> first | exact pos u | rfl),
    Finset.sum_le_sum (fun u _=>by split <;> first | exact le_rfl | exact pos u)⟩

theorem odd_half_loss (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    {z:Word 6} (ne:z≠0) (ξ:Word 2) (even:2∣D.layerMass z)
    (odd:(D.halfMass z ξ:F)=1) : D.layerMass z-1≤D.loss z ξ := by
  have ⟨a,b⟩:=D.half_bounds hd ev z ne ξ
  have p: D.halfMass z ξ % 2 = 1 := by
    rw [show (1:F)=((1:ℤ):F) from rfl,ZMod.intCast_eq_intCast_iff'] at odd
    exact odd
  have x : 1≤D.halfMass z ξ := by omega
  have y : 1≤D.layerMass z-D.halfMass z ξ := by omega
  have lo := mul_nonneg (by omega : 0≤D.halfMass z ξ-1) (by omega : 0≤D.layerMass z-D.halfMass z ξ-1)
  unfold loss
  nlinarith only [lo]

theorem capped_joint_loss (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    {z:Word 6} (ne:z≠0) (v:D.layerMass z=4) (cap:∀ u,D.ht z u≤3) :
    6≤D.loss z r01+D.loss z r10+D.loss z r11 := by
  rw [D.joint_loss,v,sum_four]
  have pos (u:Word 2):0≤D.ht z u:=height_nonneg_word hd ev _ (fun e=>ne (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp e)))
  have v' := v
  rw [layerMass,sum_four] at v'
  let a (u:Word 2) : Fin 4 := ⟨(D.ht z u).toNat,by have := cap u; omega⟩
  have e (u:Word 2):(a u).val=D.ht z u := Int.toNat_of_nonneg (pos u)
  have table:∀ a b c d:Fin 4,(a.val:ℤ)+b.val+c.val+d.val=4 →
      6≤(4:ℤ)^2-((a.val:ℤ)^2+(b.val:ℤ)^2+(c.val:ℤ)^2+(d.val:ℤ)^2) := by decide
  simpa only [e] using table (a 0) (a r01) (a r10) (a r11) (by simpa only [e] using v')
end Binary57.Chart
