import Binary57.SmallSignals
import Binary57.IsotropicSplit
namespace Binary57.TriangleQ
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

def join (a y:Word 2) : Word 4 := ![a 0,a 1,y 0,y 1]
def low (x:Word 4) : Word 2 := ![x 0,x 1]
def high (x:Word 4) : Word 2 := ![x 2,x 3]
def block : (Word 2×Word 2) ≃ Word 4 where
  toFun t := join t.1 t.2
  invFun x := (low x,high x)
  left_inv := by decide
  right_inv := by decide
def swap4 : Word 4 →ₗ[F] Word 4 where
  toFun x := ![x 1,x 0,x 3,x 2]
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' r x := by funext i; fin_cases i <;> rfl

private theorem weight_floor (f : Word 4 → F)
    (pf : ∀ a b x,diff b (diff a f) x=dot a (swap4 b)) : 6≤mass f := by
  have pol : HasPolar f swap4 := by
    intro x a
    have h := pf x a 0
    simp only [diff,zero_add,add_comm a x] at h
    rw [←h]; exact (by decide : ∀ z r s t:F,z=r+(s+t)+(z-s-(r-t))) _ _ _ _
  have g := gauss_squared pol
  have eq : swap4.range=⊤ := LinearMap.range_eq_top.mpr (fun x =>
    ⟨swap4 x,by funext i; fin_cases i <;> rfl⟩)
  rw [eq,finrank_top,Module.finrank_fin_fun] at g
  have w := signed_weight f
  change (∑ x,sign (f x))=(2:ℤ)^4-2*(mass f:ℤ) at w
  rw [w] at g; norm_num1 at g
  by_contra! small
  have cap : (mass f:ℤ)≤5 := by omega
  rcases g with h|h <;> nlinarith [sq_nonneg (5-(mass f:ℤ))]

 

theorem no_light_slices (f : Word 4 → F)
    (pf : ∀ a b x,diff b (diff a f) x=dot a (swap4 b))
    (bound : ∀ y:Word 2,(∑ a:Word 2,(f (join a y)).val)≤2) : False := by
  have single (y:Word 2) : (∑ a:Word 2,(f (join a y)).val)≤1 := by
    let b0 : Word 4 := ![1,0,0,0]
    let b1 : Word 4 := ![0,1,0,0]
    have eq := pf b0 b1 (join 0 y)
    have pair : dot b0 (swap4 b1)=1 := by change dot ![1,0,0,0] ![1,0,0,0]=1; decide
    have words : ∀ y:Word 2,join 0 y+b1+b0=join r11 y ∧ join 0 y+b1=join r01 y ∧ join 0 y+b0=join r10 y := by
      dsimp only [b0,b1]; decide
    unfold diff at eq
    rw [(words y).1,(words y).2.1,(words y).2.2,pair] at eq
    have b := bound y; rw [sum_four] at b ⊢
    exact (by decide : ∀ a b c d:F,d-b-(c-a)=1 → a.val+b.val+c.val+d.val≤2 → a.val+b.val+c.val+d.val≤1) _ _ _ _ eq b
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => single y)
  have massE := block.sum_comp (fun x:Word 4 => (f x).val)
  rw [Fintype.sum_prod_type] at massE
  change (∑ a:Word 2,∑ y:Word 2,(f (join a y)).val)=mass f at massE
  rw [Finset.sum_comm] at massE
  rw [massE] at h
  simp only [Finset.sum_const,Finset.card_univ,show Fintype.card (Word 2)=4 by decide,nsmul_eq_mul,mul_one] at h
  have low := weight_floor f pf; omega

end Binary57.TriangleQ
