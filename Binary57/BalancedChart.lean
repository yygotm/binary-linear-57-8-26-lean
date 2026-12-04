import Binary57.ChartSupport
import Binary57.RadicalPeriod
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

 

def rootChange (j : Fin 3) (x : Word 2) : Word 2 :=
  if j=0 then x else if j=1 then ![x 1,x 0] else ![x 0+x 1,x 1]

def rootEquiv (j : Fin 3) : Word 2 ≃ₗ[F] Word 2 where
  toFun := rootChange j
  invFun := rootChange j
  left_inv := (by decide : ∀ j x,rootChange j (rootChange j x)=x) j
  right_inv := (by decide : ∀ j x,rootChange j (rootChange j x)=x) j
  map_add' := (by decide : ∀ j x y,rootChange j (x+y)=rootChange j x+rootChange j y) j
  map_smul' := (by decide : ∀ j (s : F) x,rootChange j (s • x)=s • rootChange j x) j

structure BalancedChart (C : BinaryCode 57) extends Chart C 6 2 where
  eta : ∀ u : Word 2,halfBit (coords (0,u)).val=u 0

theorem balanced_chart {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x : C, 2 ∣ wt x.val)
    (hdim : Module.finrank F (radical C)=2) (hz : delta C=128) :
    Nonempty (BalancedChart C) := by
  obtain ⟨D⟩ := exists_chart (q:=6) hk hdim (by decide)
  let g := fun u : Word 2 => halfBit (D.rootL u).val
  have add (u v : Word 2) : g (u+v)=g u+g v := by
    dsimp only [g]; rw [map_add,halfBit_add ev,show dot (D.rootL u).val (D.rootL v).val=0 from D.root v (D.rootL u),add_zero]
  obtain ⟨c,cr,cq⟩ := nonsingular_root_exists hk ev hz
  rw [← D.root_range hdim] at cr
  obtain ⟨v,hv⟩ := cr
  have gv : g v=1 := by dsimp only [g]; rw [hv,cq]
  have bits (u : Word 2) : u= u 0 • ![1,0] + u 1 • ![0,1] := by revert u; decide
  have sm (t : F) (u : Word 2) : g (t • u) = t*g u := by
    rcases (by decide : ∀ t : F,t=0 ∨ t=1) t with rfl|rfl <;> simp [g,halfBit]
  have rep (u : Word 2) : g u=u 0*g ![1,0]+u 1*g ![0,1] := by
    conv_lhs => rw [bits u,add,sm,sm]
  have ne : g ![1,0]≠0 ∨ g ![0,1]≠0 := by
    by_contra! both; rw [rep,both.1,both.2] at gv; simp at gv
  have tab : ∀ a b : F,a≠0 ∨ b≠0 →
    ∃ j : Fin 3,∀ u : Word 2,rootChange j u 0*a + rootChange j u 1*b=u 0 := by decide
  obtain ⟨j,he⟩ := tab _ _ ne
  let D' : Chart C 6 2 := {
    coords := ((LinearEquiv.refl F (Word 6)).prodCongr (rootEquiv j)).trans D.coords
    root := fun u => D.root (rootChange j u) }
  refine ⟨⟨D',?_⟩⟩
  intro u
  change g (rootChange j u)=u 0
  exact (rep _).trans (he u)

end Binary57
