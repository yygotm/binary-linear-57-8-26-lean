import Binary57.RestrictedScalarPrice
import Binary57.PentagonClose
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {C:BinaryCode 57} {D:Chart C 6 2} {v:Word 6→ℤ} {M:MassModel D v}

def twoFour (v:ℤ) : ℤ := if v=2 then 1 else if v=4 then 3 else 0
def baseBit (v h:ℤ) := twoFour v*((h%2):ℤ)

private theorem small_cost_table : ∀ m u:Fin 5,u.val≤m.val→
    baseBit m.val u.val≤(u.val:ℤ)*(m.val-u.val) ∧
    (m.val=4→u.val%2=0→4∣(u.val:ℤ)*(m.val-u.val)) := by decide +kernel

theorem even_base (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (x:Word 6) (nz:x≠0) (small:v x≤4) (ξ:Word 2):
    twoFour (v x)*((ZMod.val (D.halfMass (M.coord x) ξ:F)):ℤ)≤D.loss (M.coord x) ξ ∧
    (v x=4→(D.halfMass (M.coord x) ξ:F)=0→4∣D.loss (M.coord x) ξ) := by
  have w:=D.half_bounds hd ev (M.coord x) (M.coord.map_ne_zero_iff.mpr nz) ξ
  rw [M.off x nz] at w
  let j:=D.halfMass (M.coord x) ξ
  have a:0≤v x:=by omega
  let m:Fin 5:=⟨(v x).toNat,by omega⟩
  let n:Fin 5:=⟨j.toNat,by omega⟩
  have eqm:(m.val:ℤ)=v x:=Int.toNat_of_nonneg a
  have eqn:(n.val:ℤ)=j:=Int.toNat_of_nonneg w.1
  have b:n.val≤m.val:=by exact_mod_cast (eqn.trans_le (w.2.trans_eq eqm.symm))
  have h:=small_cost_table m n b
  have natp:((j:F).val:ℤ)=j%2:=by
    exact ZMod.val_intCast j
  have loss:D.loss (M.coord x) ξ=j*(v x-j):=by unfold Chart.loss; rw [M.off x nz]
  rw [loss,natp]
  change baseBit (v x) j≤j*(v x-j) ∧ _ 
  have four:(m.val=4 ↔ v x=4):=by omega
  have parity:(n.val%2=0 ↔ (j:F)=0):=by
    constructor
    · intro h
      have e:((j:F).val)=0:=by omega
      exact (ZMod.val_eq_zero _).mp e
    · intro h
      rw [h,ZMod.val_zero,Nat.cast_zero] at natp
      omega
  simpa only [baseBit,eqm,eqn,four,parity] using h

theorem normalized_bit (A:Fit M S 1 ξ) (x:Word 5) (par:2∣v (S (x,1))) :
    (D.halfMass (M.coord (S (x,1))) ξ:F)=poly A.coeff x := by
  have e:(v (S (x,1)):F)=0:=by
    have z:((v (S (x,1)):F).val:ℤ)=v (S (x,1))%2 := by
      rw [ZMod.val_intCast]; omega
    apply (ZMod.val_eq_zero _).mp; omega
  rcases A.orient (S (x,1)) with a|a
  · exact (congrArg (fun t:ℤ=>(t:F)) a).symm.trans (A.even_coeff x)
  · have h:=A.even_coeff x
    rw [a,Int.cast_sub,e,zero_sub,show ∀ t:F,-t=t by decide] at h
    exact h

theorem high_extra (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (x:Word 6) (nz:x≠0) (four:v x=4) (cap:∀ u,D.ht (M.coord x) u≤3)
    (b:∀ ξ:Word 2,ξ≠0→(D.halfMass (M.coord x) ξ:F)=0) :
    8≤D.loss (M.coord x) r01+D.loss (M.coord x) r10+D.loss (M.coord x) r11 := by
  have t:=D.capped_joint_loss hd ev (M.coord.map_ne_zero_iff.mpr nz) ((M.off x nz).trans four) cap
  have p (ξ:Word 2) (ne:ξ≠0):4∣D.loss (M.coord x) ξ:=
    (even_base (M:=M) hd ev x nz (by omega) ξ).2 four (b ξ ne)
  have a:=p r01 (by decide); have b:=p r10 (by decide); have c:=p r11 (by decide)
  omega
theorem three_bits (M:MassModel D v) (x:Word 6):
    (D.halfMass (M.coord x) r01:F)+(D.halfMass (M.coord x) r10:F)+
    (D.halfMass (M.coord x) r11:F)=0 := by
  unfold halfMass
  simp only [sum_four,show dot r01 0=0 by decide,show dot r01 r01=1 by decide,
    show dot r01 r10=0 by decide,show dot r01 r11=1 by decide,show dot r10 0=0 by decide,
    show dot r10 r01=0 by decide,show dot r10 r10=1 by decide,show dot r10 r11=1 by decide,
    show dot r11 0=0 by decide,show dot r11 r01=1 by decide,show dot r11 r10=1 by decide,
    show dot r11 r11=0 by decide,zero_ne_one,ite_false,ite_true,zero_add,add_zero,Int.cast_add]
  exact (by decide : ∀ a b c:F,(a+c)+(b+c)+(a+b)=0) _ _ _

end Binary57.LocalPrices
