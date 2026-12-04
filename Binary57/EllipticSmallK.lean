import Binary57.EllipticDegree
import Binary57.GoodCount
import Binary57.ThreeWords
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
variable {C:BinaryCode 57}

theorem no_two_to_four (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (top:∀ x:C,wt x.val≤44) (two:2≤(nonsing C).card) : 5≤(nonsing C).card := by
  by_contra! small
  have many:=good_almost hk hd ev hf hi top
  obtain ⟨a,ma⟩:=Finset.card_pos.mp (show 0<(goods C).card by omega)
  have cap:=good_degree_cap hk hd ev hf hi ell hr a ma
  have n:(nonsing C).card=4 := by omega
  let S:=goods C
  have all (x y:C) (mx:x∈S) (my:y∈S) : dot x.val y.val=0 := by
    apply (Binary60.Low.bitCases _).resolve_right; intro pair
    have eq:=cross_formula hk ev hf hi ell hr x y (in_goods mx).1 (in_goods my).1 pair
    have pos:=cross_nonneg hd ev x y
    have sum:=L_nonneg hd ev (x+y)
    have vx:=good_L hi x mx; have vy:=good_L hi y my; rw [n] at eq; omega
  have g:3≤S.card := by change 3≤(goods C).card; omega
  let e:=Fintype.equivFin S
  let f (i:Fin 3) : S := e.symm (Fin.castLE (show 3≤Fintype.card S by simpa only [Fintype.card_coe] using g) i)
  have inj:Function.Injective (fun i=>(f i).val) := by
    intro i j h; apply Fin.ext
    have z:=e.symm.injective (Subtype.ext h : f i=f j)
    exact congrArg (fun k:Fin (Fintype.card S)=>k.val) z
  have m (i:Fin 3) := (f i).property
  exact triangle_contra hk hd ev hi hr (f 0).val (f 1).val (f 2).val (in_goods (m 0)) (in_goods (m 1)) (in_goods (m 2))
    (fun z=>(by decide : (0:Fin 3)≠1) (inj z)) (fun z=>(by decide : (0:Fin 3)≠2) (inj z)) (fun z=>(by decide : (1:Fin 3)≠2) (inj z))
    (all _ _ (m 0) (m 1)) (all _ _ (m 0) (m 2)) (all _ _ (m 1) (m 2))
end Binary57.Marks
