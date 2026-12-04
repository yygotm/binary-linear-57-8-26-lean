import Binary57.TriangleSpace
namespace Binary57.Triangle
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} (A:Triangle C)

def onU (p:Fin 57) := (lincol C p).comp A.U
noncomputable def inactive : Finset (Fin 57) := Finset.univ.filter (fun p => A.onU p=0)

theorem mean_sign (x:C) : (∑ u:Word 3,(wt (x+A.U u).val:ℤ))=
    4*57-4*∑ i∈A.inactive,sign (x.val i) := by
  have w (u:Word 3) := signed_univ (x+A.U u).val
  have rows := Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _ => w u)
  change (∑ u:Word 3,∑ i:Fin 57,sign (x.val i+A.onU i u))=
      ∑ u:Word 3,((57:ℤ)-2*(wt (x+A.U u).val:ℤ)) at rows
  simp only [sign_add,←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    show Fintype.card (Word 3)=8 by decide,nsmul_eq_mul,Nat.cast_ofNat] at rows
  rw [Finset.sum_comm] at rows; simp only [←Finset.mul_sum] at rows
  have ch (i:Fin 57) : (∑ u:Word 3,sign (A.onU i u))=if A.onU i=0 then 8 else 0 := by
    have eq : (A.onU i).toAddMonoidHom=0 ↔ A.onU i=0 :=
      ⟨fun h => LinearMap.ext (fun u => DFunLike.congr_fun h u),fun h => congrArg LinearMap.toAddMonoidHom h⟩
    change (∑ u:Word 3,sign ((A.onU i).toAddMonoidHom u))=_
    simpa only [eq,show Fintype.card (Word 3)=8 by decide,Nat.cast_ofNat] using char_sum (A.onU i).toAddMonoidHom
  simp_rw [ch] at rows
  simp only [mul_ite,mul_zero,←Finset.sum_filter,←Finset.sum_mul] at rows
  unfold inactive; omega

theorem inactive_eq (hk : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (hi : Function.Injective (column C)) : A.inactive=Finset.univ.map A.pt := by
  have inc : Finset.univ.map A.pt ⊆ A.inactive := by
    intro i h; obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,LinearMap.ext (fun u => ?_)⟩
    exact congrFun (A.U_bits u) j
  symm; apply Finset.eq_of_subset_of_card_le inc
  have total := A.mean_sign 0
  simp only [zero_add,Submodule.coe_zero,Pi.zero_apply,show sign 0=1 by decide,Finset.sum_const,nsmul_eq_mul,mul_one] at total
  have f0 : heightParity (0:C).val=1 := by norm_num [heightParity,height,halfBit]; decide
  let floor (u:Word 3) : ℤ := if u=0 then 0 else if (∑ i,u i)=0 then 32 else 30
  have byword (u:Word 3) : floor u≤wt (A.U u).val := by
    by_cases z:u=0
    · simp [floor,z]
    have nz : (A.U u).val≠0 := fun h => z (A.U_inj hi ev ((Subtype.ext h).trans A.U.map_zero.symm))
    have d := hk _ (A.U u).property nz
    have per := A.period_zero 0 rfl u; rw [zero_add,f0] at per
    have e := four_height (ev (A.U u)); have sq := A.q_U ev u
    have odd := (ZMod.intCast_eq_intCast_iff' (height (A.U u).val) 1 2).mp (by rwa [Int.cast_one])
    change 26≤wt (A.U u).val at d
    change 4*height (A.U u).val=(wt (A.U u).val:ℤ)-28+2*((halfBit (A.U u).val).val:ℤ) at e
    rw [sq] at e; simp only [floor,if_neg z]
    rcases Binary60.Low.bitCases (∑ i,u i) with b|b
    · rw [b,ZMod.val_zero] at e; rw [if_pos b]; omega
    · rw [b,show (1:F).val=1 by decide] at e
      rw [if_neg (by rw [b]; decide)]; omega
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => byword u)
  have sum : (∑ u:Word 3,floor u)=216 := by dsimp only [floor]; decide +kernel
  rw [sum] at bound
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin]; omega

theorem mean (hk : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (hi : Function.Injective (column C)) (x:C) :
    (∑ u:Word 3,(wt (x+A.U u).val:ℤ))=216+8*(wt (A.bits x):ℤ) := by
  have e := A.mean_sign x; rw [A.inactive_eq hk ev hi,Finset.sum_map] at e
  change _=4*57-4*(∑ i:Fin 3,sign (A.bits x i)) at e
  have s := signed_univ (A.bits x)
  change (∑ i:Fin 3,sign (A.bits x i))=3-2*(wt (A.bits x):ℤ) at s
  omega
end Binary57.Triangle
