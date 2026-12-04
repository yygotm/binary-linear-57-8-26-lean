import Binary57.TriangleObstruction
namespace Binary57.Triangle.ChartData
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic TriangleQ
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} {A:Triangle C} (D:ChartData A)
private def glue (a:Word 2) (t:F) : Word 3 := ![a 0,a 1,t]
private def glueE : (Word 2×F) ≃ Word 3 where
  toFun p := glue p.1 p.2
  invFun x := (![x 0,x 1], x 2)
  left_inv := by decide
  right_inv := by decide

include D in
theorem impossible (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) : False := by
  apply no_light_slices D.F11 (D.polynomial hd ev hi)
  intro y
  let x := D.Y y+D.v 0+D.v 1
  have bx : A.bits x=basis3 0+basis3 1 := by
    funext j
    change (D.Y y).val (A.pt j)+(D.v 0).val (A.pt j)+(D.v 1).val (A.pt j)=_
    rw [show (D.Y y).val (A.pt j)=0 from congrFun (D.neutral _) j,zero_add]
    exact congrArg₂ (·+·) (congrFun (D.dual _) j) (congrFun (D.dual _) j)
  have s := A.height_sum hd ev hi x (by rw [bx]; decide)
  rw [bx,show wt (basis3 0+basis3 1)=2 by decide] at s
  have nn (u:Word 3) : 0≤height (x+A.U u).val := Chart.height_nonneg_word hd ev _ (by
    intro z; have e := (A.bitshift x u).trans bx; rw [z] at e
    exact (by decide : (0:Word 3)≠basis3 0+basis3 1) e)
  let g (u:Word 3) := ((heightParity (x+A.U u).val).val:ℤ)
  have le (u:Word 3) : g u≤height (x+A.U u).val := by
    have lo:=nn u
    by_cases z:height (x+A.U u).val=0
    · dsimp only [g,heightParity]; rw [z]; decide
    · have h: (heightParity (x+A.U u).val).val<2 := ZMod.val_lt _
      dsimp only [g]; omega
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => le u)
  rw [s] at bound
  have fibre (a:Word 2) (t:F) : g (glue a t)=((D.F11 (join a y)).val:ℤ) := by
    have eq : glue a t=embed a+t • basis3 2 := (by decide : ∀ a:Word 2,∀ t:F,glue a t=embed a+t • basis3 2) _ _
    have bit : (x+A.U (embed a)).val (A.pt 2)=0 := congrFun ((A.bitshift _ _).trans bx) 2
    have pg : heightParity (x+A.U (glue a t)).val=heightParity (x+A.U (embed a)).val := by
      rw [eq,map_add,map_smul,A.U_unit,←add_assoc]
      rcases Binary60.Low.bitCases t with z|z
      · rw [z,zero_smul,add_zero]
      · rw [z,one_smul]; exact (A.good 2).2 _ bit
    dsimp only [g]; rw [pg]
    have w : x+A.U (embed a)=D.sliceL (join a y)+D.v 0+D.v 1 := by
      change D.Y y+D.v 0+D.v 1+A.U (embed a)=A.U (embed (low (join a y)))+D.Y (high (join a y))+D.v 0+D.v 1
      have z := block.left_inv (a,y)
      change (low (join a y),high (join a y))=(a,y) at z
      rw [show low (join a y)=a from congrArg Prod.fst z,show high (join a y)=y from congrArg Prod.snd z]; abel
    rw [w]; rfl
  have split := glueE.sum_comp g
  rw [Fintype.sum_prod_type] at split
  change (∑ a:Word 2,∑ t:F,g (glue a t))=∑ u:Word 3,g u at split
  simp only [fibre,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_ofNat,←Finset.mul_sum] at split
  have cast : (∑ a:Word 2,((D.F11 (join a y)).val:ℤ))≤2 := by omega
  exact_mod_cast cast

end Binary57.Triangle.ChartData
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
theorem triangle_free {C:BinaryCode 57} (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0) :
    ¬Nonempty (Triangle C) := by
  rintro ⟨A⟩; obtain ⟨D⟩ := A.chartData hk hi ev hr
  exact D.impossible hk hd ev hi
end Binary57
