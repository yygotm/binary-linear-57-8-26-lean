import Binary57.NineOnePairTable
import Binary57.NineOneTParity

namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks Binary57.NineOneModes
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.constructorNameAsVariable false

 
private theorem table_from_product {X:Type*} (P:Finset X) (a b:X→ℤ)
    (bounds:∀ x∈P,0≤a x ∧ a x≤8 ∧ 0≤b x ∧ b x≤8)
    (z:(∑ x∈P,(a x/2)*(b x/2))=0) :
    ∃ t:X→PairTable,∀ x∈P,
      ((t x).low:ℤ)=min (a x) (b x) ∧ ((t x).high:ℤ)=max (a x) (b x) := by
  have nz (x:X) (hx:x∈P):0≤(a x/2)*(b x/2):=by
    obtain ⟨la,_,lb,_⟩:=bounds x hx
    exact mul_nonneg (by omega) (by omega)
  have cap (x:X) (hx:x∈P):min (a x) (b x)≤1 := by
    have t:=Finset.single_le_sum (s:=P) (f:=fun x=>(a x/2)*(b x/2)) nz hx
    rw [z] at t
    rcases mul_eq_zero.mp (le_antisymm t (nz x hx)) with h|h
    · exact (min_le_left _ _).trans (by omega)
    · exact (min_le_right _ _).trans (by omega)
  let t (x:X):PairTable:=
    if hx:x∈P then
      ⟨(min (a x) (b x)).toNat,(max (a x) (b x)).toNat,
        Int.toNat_le_toNat ((min_le_left _ _).trans (le_max_left _ _)),
        by have :=cap x hx; omega,
        by obtain ⟨_,l,_,r⟩:=bounds x hx; omega⟩
    else ⟨0,0,le_rfl,by decide,by decide⟩
  refine ⟨t,fun x hx=>?_⟩
  have p:=bounds x hx
  change (((t x).low:ℤ)=_) ∧ (((t x).high:ℤ)=_)
  unfold t
  rw [dif_pos hx]
  exact ⟨Int.toNat_of_nonneg (le_min p.1 p.2.2.1),Int.toNat_of_nonneg (p.1.trans (le_max_left _ _))⟩

variable {C:BinaryCode 57}

structure RealizedPairs (C:BinaryCode 57) (c:C) (j:Fin 57) where
  table:C→PairTable
  l:∀ x∈(Binary58.half C j).erase 0,((table x).low:ℤ)=min (tval x.val) (tval (x+c).val)
  h:∀ x∈(Binary58.half C j).erase 0,((table x).high:ℤ)=max (tval x.val) (tval (x+c).val)

private theorem t_cap (ev:∀ x:C,2∣wt x.val) (cap:∀ x:C,wt x.val≤42) (x:C) :
    tval x.val≤8 := by
  have w:=weight_t (ev x)
  change (wt x.val:ℤ)=26+2*tval x.val at w
  have h:=cap x
  omega

theorem pair_realized (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (cap:∀ x:C,wt x.val≤42) (c:C) (j:Fin 57) (on:c.val j≠0) (zeros:products c j=0):
    Nonempty (RealizedPairs C c j) := by
  have bounds (x:C) (hx:x∈(Binary58.half C j).erase (0:C)):0≤tval x.val ∧ tval x.val≤8 ∧
      0≤tval (x+c).val ∧ tval (x+c).val≤8 := by
    have h:0≤tval x.val ∧ 0≤tval (x+c).val:=Binary57.pair_nonneg (C:=C) hd c x j on hx
    obtain ⟨a,b⟩:=h
    exact ⟨a,t_cap ev cap x,b,t_cap ev cap (x+c)⟩
  have z:(∑ x∈(Binary58.half C j).erase (0:C),(tval x.val/2)*(tval (x+c).val/2))=0 := by
    have h (x:C):tval x.val/2=height x.val:=(tParity_height ev x).2.symm
    simp only [h]
    exact zeros
  obtain ⟨t,e⟩:=table_from_product ((Binary58.half C j).erase (0:C)) (fun x=>tval x.val) (fun x=>tval (x+c).val) bounds z
  exact ⟨⟨t,fun x hx=>(e x hx).1,fun x hx=>(e x hx).2⟩⟩

end Binary57.Chart.OneProjection
