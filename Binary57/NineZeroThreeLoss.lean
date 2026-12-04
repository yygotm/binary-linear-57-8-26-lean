import Binary57.NineZeroFit
namespace Binary57.NineZero
open Binary58 BinaryBasics CodeArithmetic Chart Marks PairNormal
open Binary57.LocalPrices Binary57.LocalPrices.EvenAux Binary57.LocalPrices.JointCheck
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2250000

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:Data} (M:MassModel D T.height)

theorem nine_three_loss (V:Verified T) (g:Fin 3≃Fin 3) (a:Fin 3→Fin 32)
    (fit:∀ i:Fin 3,∀ x:Fin 64,(hbit M (threeDirections (g i)) (pt x.val)).val=T.bit (a i) x)
    (qb:∀ x:Word 6,(D.qBase (M.coord x)).val=T.quad x)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=9) (top:∀ x:C,wt x.val≤44) :
    (fixedCost T (a 0) (a 1) (a 2):ℤ)≤
      ∑ i:Fin 3,∑ x∈Finset.univ.erase 0,D.loss (M.coord x) (threeDirections (g i)) := by
  unfold fixedCost
  rw [cast_sum_list]
  have loss (i:Fin 3):
      (∑ x∈Finset.univ.erase 0,D.loss (M.coord x) (threeDirections (g i)))=
      ∑ j:Fin 63,D.loss (M.coord (point j)) (threeDirections (g i)) :=
    (sum_nonzero _).symm
  simp only [loss]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  have h:=nine_local_cost D hk hd ev hf hi br hr empty m top (M.coord (point j))
    (M.coord.map_ne_zero_iff.mpr (point_ne j)) (T.heights j.succ)
    (by rw [M.off _ (point_ne j),Data.height,point_idx]) (V.shape.1 j.succ).1 (V.shape.1 j.succ).2.1
  dsimp only at h
  rw [qb,Data.quad,point_idx] at h
  have parity:(∑ i:Fin 3,(hbit M (threeDirections i) (point j)).val)=
      T.bit (a 0) j.succ+T.bit (a 1) j.succ+T.bit (a 2) j.succ := by
    rw [←Equiv.sum_comp g (fun i=>(hbit M (threeDirections i) (point j)).val),Fin.sum_univ_three]
    rw [←fit 0 j.succ,←fit 1 j.succ,←fit 2 j.succ]
    rfl
  change (evalLow (T.heights j.succ) (T.quadratic j.succ)
    (∑ i:Fin 3,(hbit M (threeDirections i) (point j)).val):ℤ)≤_ at h
  rw [parity] at h
  rw [Equiv.sum_comp g (fun i=>D.loss (M.coord (point j)) (threeDirections i))]
  exact h

theorem nine_three_bits (g:Fin 3≃Fin 3) (x:Word 6):
    hbit M (threeDirections (g 0)) x+hbit M (threeDirections (g 1)) x=
      hbit M (threeDirections (g 2)) x := by
  have h:=three_bits M x
  change hbit M (threeDirections 0) x+hbit M (threeDirections 1) x+
    hbit M (threeDirections 2) x=0 at h
  have t:=Equiv.sum_comp g (fun i=>hbit M (threeDirections i) x)
  rw [Fin.sum_univ_three,Fin.sum_univ_three,h] at t
  exact (by decide : ∀ a b c:F,a+b+c=0→a+b=c) _ _ _ t

end Binary57.NineZero
