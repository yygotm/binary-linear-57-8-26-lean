import Binary57.SectorCoordinates
import Binary57.EllipticNoSix
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic EdgeColor
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57}
theorem orthogonal_group_cap (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0) (S:Finset C)
    (ok:∀ x∈S,GoodWord x) (orth:∀ x∈S,∀ y∈S,dot x.val y.val=0):S.card≤2:=by
  by_contra! big
  let e:Fin 3 ↪ S := (Fin.castLEEmb (show 3≤Fintype.card S by rw [Fintype.card_coe]; omega)).trans (Fintype.equivFin S).symm.toEmbedding
  let v (i:Fin 3):C:=(e i).val
  have m (i:Fin 3):v i∈S:=(e i).property
  have n {i j:Fin 3} (ne:i≠j):v i≠v j:=fun h=>ne (e.injective (Subtype.ext h))
  exact triangle_contra hk hd ev hi hr _ _ _ (ok _ (m 0)) (ok _ (m 1)) (ok _ (m 2))
    (n (by decide : (0:Fin 3)≠1)) (n (by decide : (0:Fin 3)≠2)) (n (by decide : (1:Fin 3)≠2))
    (orth _ (m 0) _ (m 1)) (orth _ (m 0) _ (m 2)) (orth _ (m 1) _ (m 2))

 
theorem six_class_cap (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0) (S:Finset C) (ok:∀ x∈S,GoodWord x)
    (label:C→Fin 6) (law:∀ x∈S,∀ y∈S,label x=label y → dot x.val y.val=0):
    S.card≤12 ∧ (∀ w:C,GoodWord w → w∉S → (∀ x∈S,dot w.val x.val=0) → S.card≤6):=by
  have map:∀ x∈S,label x∈(Finset.univ:Finset (Fin 6)):=fun _ _=>Finset.mem_univ _
  have count:=Finset.card_eq_sum_card_fiberwise map
  have sum_bound (n:ℕ) (fn:∀ i:Fin 6,(S.filter (fun x=>label x=i)).card≤n):S.card≤6*n:=by
    have up:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>fn i); rw [←count] at up
    simpa using up
  constructor
  · apply sum_bound 2; intro i
    apply orthogonal_group_cap hk hd ev hi hr _ (fun x h=>ok x (Finset.mem_filter.mp h).1)
    intro x mx y my; obtain ⟨sx,lx⟩:=Finset.mem_filter.mp mx; obtain ⟨sy,ly⟩:=Finset.mem_filter.mp my
    exact law x sx y sy (lx.trans ly.symm)
  · intro w good out pair
    suffices bound:∀ i:Fin 6,(S.filter (fun x=>label x=i)).card≤1 by simpa using sum_bound 1 bound
    intro i; apply Finset.card_le_one.mpr; intro x mx y my; by_contra neq
    obtain ⟨sx,lx⟩:=Finset.mem_filter.mp mx; obtain ⟨sy,ly⟩:=Finset.mem_filter.mp my
    exact triangle_contra hk hd ev hi hr w x y good (ok x sx) (ok y sy) (fun e=>out (e ▸ sx))
      (fun e=>out (e ▸ sy)) neq (pair x sx) (pair y sy) (law x sx y sy (lx.trans ly.symm))
end Binary57.Marks
