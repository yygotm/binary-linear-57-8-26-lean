import Binary57.SixSectionGram
namespace Binary57.ScalarLinear
open BinaryBasics CodeArithmetic Isotropic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

 

theorem quadratic_basis_ext (q r:Word 6→F) (B D:DualPair (Word 6))
    (qa:∀ x y,q (x+y)=q x+q y+B x y) (ra:∀ x y,r (x+y)=r x+r y+D x y)
    (q0:q 0=0) (r0:r 0=0)
    (axes:∀ i,q (unit 6 i)=r (unit 6 i))
    (pairs:∀ i j,q (unit 6 i+unit 6 j)=r (unit 6 i+unit 6 j)) : q=r := by
  have eq:=Marks.dual_pair_ext B D (fun i j=>by
    have p:=pairs i j
    rw [qa,ra,axes,axes] at p
    exact add_left_cancel p)
  let L : Word 6→ₗ[F] F :=
    { toFun := fun x=>q x+r x
      map_add' := by
        intro x y
        change q (x+y)+r (x+y)=q x+r x+(q y+r y)
        rw [qa,ra,eq]
        have h:D x y+D x y=0:=(by decide : ∀ t:F,t+t=0) _
        linear_combination h
      map_smul' := by
        intro t x
        rcases Binary60.Low.bitCases t with rfl|rfl
        · change q (0 • x)+r (0 • x)=0 • (q x+r x)
          simp [q0,r0]
        · change q (1 • x)+r (1 • x)=1 • (q x+r x)
          simp }
  have z (i:Fin 6):L (unit 6 i)=0:=by
    change q (unit 6 i)+r (unit 6 i)=0
    rw [axes]; exact (by decide : ∀ t:F,t+t=0) _
  funext x
  have e:=congrArg L (decompose x)
  simp only [map_sum,map_smul,z,smul_zero,Finset.sum_const_zero] at e
  change 0=q x+r x at e
  exact (by decide : ∀ a b:F,0=a+b→a=b) (q x) (r x) e
end Binary57.ScalarLinear
