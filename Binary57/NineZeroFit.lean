import Binary57.NineZeroLocalCost
import Binary57.ThirteenFortyMeaning
namespace Binary57.NineZero
open Binary58 BinaryBasics CodeArithmetic Chart Marks PairNormal
open Binary57.LocalPrices Binary57.LocalPrices.EvenAux
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

structure Verified (T:Data) : Prop where
  rows:∀ a∈T.pivots,∀ j∈T.pivots,(∑ i,T.red a i*T.rows i j)=(if a=j then 1 else 0)
  free:Finset.univ.image T.free=Finset.univ \ T.pivots
  zeros:∀ i:Fin 17,(T.zeroRow i).val≠0 ∧ T.heights (T.zeroRow i)=0
  hits:∀ x j,T.hitOK x j
  shape:(∀ x:Fin 64,T.heights x≤6 ∧ T.heights x%2=0 ∧ T.quadratic x≤1 ∧
      (T.heights x=6→T.quadratic x=1)) ∧ (∑ i:Fin 63,(T.heights i.succ)^2)=288
  price:∀ a b:Fin 32,ninePair T a b

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:Data} (M:MassModel D T.height)

noncomputable def hbit (ξ:Word 2) (x:Word 6):F:=D.halfMass (M.coord x) ξ
noncomputable def freq (ξ:Word 2):ℕ:=(D.group (dotHom ξ)).card

theorem loss_budget_nine (V:Verified T)
    (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C)) (ub:delta C≠128)
    (ξ:Word 2) (ne:ξ≠0) (sizes:freq (D:=D) ξ=20 ∨ freq (D:=D) ξ=16 ∨ freq (D:=D) ξ=12):
    (∑ x∈Finset.univ.erase 0,D.loss (M.coord x) ξ)=(nineBudget (freq (D:=D) ξ):ℤ) := by
  have sq:(∑ x∈Finset.univ.erase 0,(T.height x)^2)=288:=by
    rw [←sum_nonzero]
    simp only [Data.height,point_idx,←Nat.cast_pow,←Nat.cast_sum,V.shape.2,Nat.cast_ofNat]
  have b:=M.loss_total hk ev hi ub ξ ne
  dsimp only at b
  change 16*(∑ x∈Finset.univ.erase 0,D.loss (M.coord x) ξ)=
    4*(∑ x∈Finset.univ.erase 0,(T.height x)^2)-64*(freq (D:=D) ξ:ℤ)+(freq (D:=D) ξ:ℤ)^2 at b
  rw [sq] at b
  rcases sizes with h|h|h <;> rw [h] at b ⊢ <;> norm_num [nineBudget] at b ⊢ <;> omega

theorem scalar_fit_nine (V:Verified T)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (ub:delta C≠128) (m:D.nConst=9)
    (ξ:Word 2) (ne:ξ≠0) (sizes:freq (D:=D) ξ=20 ∨ freq (D:=D) ξ=16 ∨ freq (D:=D) ξ=12) :
    ∃ a:Fin 32,(∀ x:Fin 64,(hbit M ξ (pt x.val)).val=T.bit a x) ∧ feasible T (freq (D:=D) ξ) a := by
  have van (x:Word 6) (xn:x≠0) (z:T.height x=0):hbit M ξ x=0:=by
    have b:=D.half_bounds hd ev (M.coord x) (M.coord.map_ne_zero_iff.mpr xn) ξ
    rw [M.off x xn,z] at b
    unfold hbit
    rw [le_antisymm b.2 b.1,Int.cast_zero]
  obtain ⟨a,form⟩:=span T V.rows V.free V.zeros V.hits (hbit M ξ) (M.parity_degree ev ξ ne) van
  refine ⟨a,form,?_,?_,?_⟩
  · have z:=D.heights_plane hk ev ub 0
    change 2*D.layerMass 0=_ at z
    rw [m,show D.qBase 0=0 by simp [qBase,halfBit],show D.aConst 0=0 by simp [aConst]] at z
    norm_num at z
    have h:=M.parity_origin hk ev ub ξ ne
    change 4*D.halfMass (M.coord 0) ξ=(freq (D:=D) ξ:ℤ)+2*D.layerMass 0 at h
    rw [←form,show (0:Fin 64).val=0 from rfl,pt_zero]
    unfold hbit
    rcases sizes with u|u|u <;> rw [u] at h ⊢
    · rw [show D.halfMass (M.coord 0) ξ=3 by omega]; decide
    · rw [show D.halfMass (M.coord 0) ξ=2 by omega]; decide
    · rw [show D.halfMass (M.coord 0) ξ=1 by omega]; decide
  · have total:=loss_budget_nine M V hk ev hi ub ξ ne sizes
    have pointwise (i:Fin 63):
        (((T.heights i.succ-1:ℕ)*T.bit a i.succ:ℕ):ℤ)≤D.loss (M.coord (point i)) ξ := by
      have b:=D.half_bounds hd ev (M.coord (point i)) (M.coord.map_ne_zero_iff.mpr (point_ne i)) ξ
      have eq:=M.off (point i) (point_ne i)
      rw [Data.height,point_idx] at eq
      rw [eq] at b
      have p:=baseLocal (T.heights i.succ) (D.halfMass (M.coord (point i)) ξ)
        (V.shape.1 i.succ).1 (V.shape.1 i.succ).2.1 b.1 b.2
      change ((T.heights i.succ-1:ℕ):ℤ)*((hbit M ξ (point i)).val:ℤ)≤_ at p
      unfold loss
      rw [Nat.cast_mul,eq,←form i.succ]
      exact p
    unfold baseCost
    have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pointwise i)
    rw [sum_nonzero (fun x=>D.loss (M.coord x) ξ),total,←cast_sum_list] at h
    exact_mod_cast h
  · intro i z
    rw [←form i.succ,show pt i.succ.val=point i from rfl]
    have eq:T.height (point i)=0:=by rw [Data.height,point_idx,z]; rfl
    rw [van (point i) (point_ne i) eq,ZMod.val_zero]

end Binary57.NineZero
