import Binary57.NonzeroMarkSquares
import Binary57.ZeroMarkCounts
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary60.Low (supp)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1050000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem pair_cost_formula (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (hf:full C) (hi:Function.Injective (column C)) (empty:nonsing C=∅)
    (h:ℕ) (m:D.nConst=2*h+1) (hs:D.markSum≠0) :
    let p:=∑ y,chooseTwo (D.auxD y)
    16*((36+rho h)^2+36+rho h+2*p)=63*256+144*36+320*(2*(h:ℤ)+1)+
      markCorrection (eps h) ((D.qBase D.markSum).val:ℤ) (D.planeMarkMass D.markSum) := by
  dsimp only
  have sum:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun y (_:y∈(Finset.univ:Finset (Word 6)))=>two_bin (D.auxD y))
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,D.aux_mass19 hk ev br hr hf h m hs] at sum
  have sq:=D.nonzero_sum_squares hk ev br hr hf hi empty h m hs
  rw [m] at sq; push_cast at sq; linear_combination sq-16*sum.symm

 
theorem pair_cost_range (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (hf:full C) (hi:Function.Injective (column C)) (empty:nonsing C=∅)
    (h:ℕ) (lh:4≤h) (uh:h≤7) (m:D.nConst=2*h+1) (hs:D.markSum≠0) :
    let p:=∑ y,chooseTwo (D.auxD y)
    (D.qBase D.markSum=1 → p=if h=4 then 7 else 8) ∧ 5≤p ∧ p≤10 := by
  let q:ℤ:=(D.qBase D.markSum).val; let z:=D.planeMarkMass D.markSum
  have bits:q=0 ∧ (z=0 ∨ z=1) ∨ q=1 ∧ z=0:=by
    rcases Binary60.Low.bitCases (D.qBase D.markSum) with e|e
    · left; refine ⟨by simp only [q,e,ZMod.val_one,ZMod.val_zero,Nat.cast_one,Nat.cast_zero],?_⟩; dsimp [z]; rw [D.mark_mass_indicator hi hr]; split <;> simp
    · right; exact ⟨by simp only [q,e,ZMod.val_one,ZMod.val_zero,Nat.cast_one,Nat.cast_zero],D.mark_singular hk ev br hi hr empty _ e⟩
  have eq:=D.pair_cost_formula hk ev br hr hf hi empty h m hs
  dsimp only at eq ⊢; change _=_+markCorrection (eps h) q z at eq
  have nums:∀ (i:ℕ) (q z p:ℤ),4 ≤ i → i ≤ 7 → (q=0 ∧ (z=0 ∨ z=1) ∨ q=1 ∧ z=0) →
      16*((36+rho i)^2+36+rho i+2*p)=63*256+144*36+320*(2*(i:ℤ)+1)+markCorrection (eps i) q z →
      (q=1 → p=if i=4 then 7 else 8) ∧ 5≤p ∧ p≤10 := by
    intro i q z p a b hz e
    rcases hz with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> interval_cases i <;> norm_num [markCorrection,eps,rho] at e ⊢ <;> omega
  obtain ⟨a,b⟩:=nums h q z _ lh uh bits eq
  exact ⟨fun e=>a (by simp only [q,e,ZMod.val_one,ZMod.val_zero,Nat.cast_one,Nat.cast_zero]),b⟩

theorem nonzero_weights (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (hf:full C) (hi:Function.Injective (column C)) (empty:nonsing C=∅)
    (h:ℕ) (lh:4≤h) (uh:h≤7) (m:D.nConst=2*h+1) (hs:D.markSum≠0) :
    mass (D.auxG h)=24 ∨ mass (D.auxG h)=28 ∨ mass (D.auxG h)=32 ∨ mass (D.auxG h)=36 := by
  let g:=D.auxG h; let b:=D.excess; let p:=∑ y,chooseTwo (D.auxD y)
  obtain ⟨_,low,high⟩:=D.pair_cost_range hk ev br hr hf hi empty h lh uh m hs
  change 5≤p at low; change p≤10 at high
  have costs:=D.aux_cost20 hk ev br hr hf h m hs
  change 2*(∑ y,b y)=36+rho h+((g 0).val:ℤ)-(mass g:ℤ) ∧
      2*((∑ y,b y*(b y-1))+∑ y∈supp g,b y)=p-(∑ y,b y) at costs
  have nn (y:Word 6):0≤b y:=by have n:=D.aux_nonnegative hd ev y; change 0≤D.auxD y/2; omega
  have np (y:Word 6):0≤b y*(b y-1):=by by_cases z:b y=0; simp [z]; exact mul_nonneg (nn y) (by have n:=nn y; omega)
  have sn:=Finset.sum_nonneg (s:=(Finset.univ:Finset (Word 6))) (fun y _=>np y)
  have an:=Finset.sum_nonneg (s:=supp g) (fun y _=>nn y)
  have bn:=Finset.sum_nonneg (s:=(Finset.univ:Finset (Word 6))) (fun y _=>nn y)
  have g0:36+rho h+((g 0).val:ℤ)=if h=4 then 38 else 40:=by
    dsimp only [g]; rcases (show h=4 ∨ h=5 ∨ h=6 ∨ h=7 by omega) with rfl|rfl|rfl|rfl <;> simp [auxG,rho,aConst,qBase,halfBit] <;> decide
  have bb:0<(∑ y,b y):=by
    by_contra! j
    have all:∀ y,b y=0:=fun y=>(Finset.sum_eq_zero_iff_of_nonneg (fun x _=>nn x)).mp (show (∑ t,b t)=0 by omega) y (Finset.mem_univ _)
    simp only [all,zero_mul,Finset.sum_const_zero] at costs; omega
  rw [g0] at costs
  have bounds:17≤mass g ∧ mass g≤38:=by split_ifs at costs <;> omega
  let r:=Module.finrank F (CodeArithmetic.polarMap (D.aux_quadratic ev h)).range
  have ub:r≤6:=by have j:=Submodule.finrank_le (CodeArithmetic.polarMap (D.aux_quadratic ev h)).range; rwa [Module.finrank_fin_fun] at j
  have w:=quadratic_weights (D.aux_quadratic ev h)
  change 2*(mass g:ℤ)=2^6 ∨ 2*(mass g:ℤ)=2^6-2^(6-r/2) ∨ 2*(mass g:ℤ)=2^6+2^(6-r/2) at w
  exact (show ∀ r u:ℕ,r≤6 → 17≤u → u≤38 →
      (2*(u:ℤ)=2^6 ∨ 2*(u:ℤ)=2^6-2^(6-r/2) ∨ 2*(u:ℤ)=2^6+2^(6-r/2)) →
      u=24 ∨ u=28 ∨ u=32 ∨ u=36 from by
    intro r u a b c d; interval_cases r <;> norm_num at d <;> omega) r _ ub bounds.1 bounds.2 w
end Binary57.Chart
