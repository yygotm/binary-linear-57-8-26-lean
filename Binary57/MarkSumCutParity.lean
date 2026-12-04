import Binary57.MarkSumCutChart
namespace Binary57.Chart.MarkCut
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {C:BinaryCode 57} {D:Chart C 6 2} (R:D.MarkCut D.markSum)

theorem corrected_mass (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (h:ℕ) (lh:4≤h) (uh:h≤7)
    (m:D.nConst=2*h+1) (nz:D.markSum≠0) (qs:D.qBase D.markSum=0) (b:F)
    (bad:(b=0 ∧ h%2=1 ∧ D.planeMarkMass D.markSum=1) ∨
      (b=1 ∧ h%2=0 ∧ D.planeMarkMass D.markSum=0)) :
    let a:=((D.auxG h 0).val:ℤ)
    let c (x:Word 5):ℤ:=D.auxD (R.map (x,b))+if R.map (x,b)=0 then a else 0
    ∑ x:Word 5,c x=8 := by
  dsimp only
  have s:=D.wrong_membership_mass hk ev hf br hr h m nz qs b bad
  have y:=R.sum_side D.auxD b
  rw [s] at y
  have atZero (x:Word 5): R.map (x,b)=0 ↔ x=0 ∧ b=0:=by
    rw [R.map.map_eq_zero_iff]
    exact Prod.mk_eq_zero
  simp only [atZero,Finset.sum_add_distrib]
  rw [y]
  rcases bad with ⟨b0,k,mem⟩|⟨b1,k,mem⟩
  · rw [b0]
    simp only [and_true,ite_true,Finset.sum_ite_eq',Finset.mem_univ]
    rcases (show h=5 ∨ h=7 by omega) with rfl|rfl <;> norm_num [rho,auxG,aConst,qBase,halfBit] <;> decide
  · rw [b1]
    simp only [one_ne_zero,and_false,ite_false,Finset.sum_const_zero,add_zero]

theorem bad_side_even (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (h:ℕ) (lh:4≤h) (uh:h≤7)
    (m:D.nConst=2*h+1) (nz:D.markSum≠0) (qs:D.qBase D.markSum=0) (b:F)
    (bad:(b=0 ∧ h%2=1 ∧ D.planeMarkMass D.markSum=1) ∨
      (b=1 ∧ h%2=0 ∧ D.planeMarkMass D.markSum=0)):
    ∀ x:Word 5,D.auxG h (R.map (x,b))=0 := by
  let g (x:Word 5):F:=D.auxG h (R.map (x,b))
  let c (x:Word 5):ℤ:=D.auxD (R.map (x,b))+(if R.map (x,b)=0 then ((D.auxG h 0).val:ℤ) else 0)
  have total:(∑ x,c x)=8:=R.corrected_mass hk ev hf br hr h lh uh m nz qs b bad
  have lean (x:Word 5):((g x).val:ℤ)≤c x:=by
    by_cases e:R.map (x,b)=0
    · simp only [g,c,e,ite_true,auxD,zero_add,le_refl]
    · have t:=D.aux_parity hk ev br hr h m (R.map (x,b)) e
      change ((D.auxD (R.map (x,b)):ℤ):F)=g x at t
      have r:=congrArg (fun a:F=>(a.val:ℤ)) t
      rw [ZMod.val_intCast] at r
      have n:=D.aux_nonnegative hd ev (R.map (x,b))
      unfold c
      rw [if_neg e,add_zero]
      omega
  have cap:mass g≤8:=by
    have p:=Finset.sum_le_sum (s:=Finset.univ) (fun x _=>lean x)
    rw [total] at p
    exact_mod_cast p
  intro x
  by_contra gx
  change g x≠0 at gx
  have pos:0<mass g:=by
    have a:=Finset.single_le_sum (f:=fun y=>(g y).val) (fun y _=>Nat.zero_le _) (Finset.mem_univ x)
    have n: (g x).val=1:=by rw [(Binary60.Low.bitCases _).resolve_left gx,ZMod.val_one]
    change (g x).val≤mass g at a
    omega
  have d:degreeLE 2 g:=R.side_degree _ (D.aux_quadratic ev h) b
  obtain ⟨K,q,_⟩:=Binary60.Low.quad5 d pos (by omega : mass g<16)
  have sz:mass g=8:=by rcases q with a|a <;> omega
  have all:(∑ x:Word 5,(c x-((g x).val:ℤ)))=0:=by
    rw [Finset.sum_sub_distrib,total,show (∑ x:Word 5,((g x).val:ℤ))=(mass g:ℤ) from (Nat.cast_sum _ _).symm,sz]
    decide
  have eq (x:Word 5):c x=((g x).val:ℤ):=by
    have t:=(Finset.sum_eq_zero_iff_of_nonneg (fun x _=>sub_nonneg.mpr (lean x))).mp all x (Finset.mem_univ _)
    omega
  have inc (x:Word 5):D.auxD (R.map (x,b))*((R.lin x).val:ℤ)=((g x).val:ℤ)*((R.lin x).val:ℤ):=by
    by_cases e:R.map (x,b)=0
    · have px:x=0:=congrArg Prod.fst (R.map.map_eq_zero_iff.mp e)
      rw [px,map_zero,ZMod.val_zero,Nat.cast_zero,mul_zero,mul_zero]
    · have t:=eq x
      change D.auxD (R.map (x,b))+(if R.map (x,b)=0 then ((D.auxG h 0).val:ℤ) else 0)=_ at t
      rw [if_neg e,add_zero] at t
      rw [t]
  have cv:=cut8 g d sz R.lin
  have t:=D.wrong_membership_cut hk ev hf br hr h m nz qs b bad R.point (R.side 0 1) R.pointSingular
  rw [R.sum_eval ev D.auxD b,Finset.sum_congr rfl (fun y _=>inc y)] at t
  omega
end Binary57.Chart.MarkCut
