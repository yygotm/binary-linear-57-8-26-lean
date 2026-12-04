import Binary57.AuxiliaryTwentyFour
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
variable {C:BinaryCode 57} (D:Chart C 6 2)

 

theorem no_kernel_inside (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    {n:ℕ} (T:Word 6→ₗ[F] Word n) (L:Submodule F (Word 6))
    (par:∀ x,((wt (T x)/2:ℕ):F)=D.qBase x+(if x∈L then 0 else 1))
    (x:Word 6) (tx:T x=0) (l:x∈L) : x=0 := by
  have center:=par x
  rw [if_pos l,add_zero,tx,show wt (0:Word n)=0 by simp [wt]] at center
  change (0:F)=D.qBase x at center
  have B (y:Word 6):D.quotientPair x y=0:=by
    have can:(y+x∈L)↔y∈L:=by
      constructor
      · intro k
        have t:=L.sub_mem k l
        rwa [add_sub_cancel_right] at t
      · intro k
        exact L.add_mem k l
    have p:=par (y+x)
    rw [map_add,tx,add_zero,if_congr can rfl rfl,D.base_add ev,←center,add_zero] at p
    rw [par y] at p
    abel_nf at p
    exact (by
      have s:=p
      linear_combination -s)
  apply D.quotientPair_inj hr
  rw [map_zero]
  apply LinearMap.ext
  intro y
  exact B y
end Binary57.Chart
