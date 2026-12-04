import Binary57.TriangleFree
import Binary57.GoodSet
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

private theorem three_inj {α:Type*} (a b c:α) (ab:a≠b) (ac:a≠c) (bc:b≠c) :
    Function.Injective ![a,b,c] := by
  intro i j eq; fin_cases i <;> fin_cases j
  · rfl
  · exact (ab eq).elim
  · exact (ac eq).elim
  · exact (ab eq.symm).elim
  · rfl
  · exact (bc eq).elim
  · exact (ac eq.symm).elim
  · exact (bc eq.symm).elim
  · rfl

private theorem three_orth {α:Type*} (B:α→α→F) (alt:∀ x,B x x=0) (sym:∀ x y,B x y=B y x)
    (x y z:α) (a:B x y=0) (b:B x z=0) (d:B y z=0) :
    ∀ i j:Fin 3,B (![x,y,z] i) (![x,y,z] j)=0 := by
  intro i j; fin_cases i <;> fin_cases j
  · exact alt _
  · exact a
  · exact b
  · exact (sym y x).trans a
  · exact alt _
  · exact d
  · exact (sym z x).trans b
  · exact (sym z y).trans d
  · exact alt _

variable {C:BinaryCode 57}
private theorem assemble (hr:Module.finrank F (radical C)=0) (v:Fin 3→C) (vi:Function.Injective v)
    (g:∀ i,GoodWord (v i)) (orth:∀ i j,dot (v i).val (v j).val=0) : Nonempty (Triangle C) := by
  choose p rep good using fun i => (g i).2
  have inj : Function.Injective (polarMap C) :=
    LinearMap.ker_eq_bot.mp ((polar_ker C).trans (Submodule.finrank_eq_zero.mp hr))
  have pi : Function.Injective p := by
    intro i j e; apply vi; apply inj; apply LinearMap.ext
    intro u; change dot u.val (v i).val=dot u.val (v j).val
    exact (rep i u).trans ((congrArg u.val e).trans (rep j u).symm)
  exact ⟨⟨⟨p,pi⟩,v,rep,fun i => (g i).1,good,orth⟩⟩

theorem triangle_contra (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0)
    (x y z:C) (gx:GoodWord x) (gy:GoodWord y) (gz:GoodWord z) (xy:x≠y) (xz:x≠z) (yz:y≠z)
    (a:dot x.val y.val=0) (b:dot x.val z.val=0) (d:dot y.val z.val=0) : False := by
  apply triangle_free hk hd ev hi hr
  apply assemble hr ![x,y,z] (three_inj x y z xy xz yz)
  · intro i; fin_cases i
    · exact gx
    · exact gy
    · exact gz
  · exact three_orth (fun u v:C => dot u.val v.val) (Symplectic.alternating ev) (fun u v => dot_comm _ _) x y z a b d
end Binary57.Marks
