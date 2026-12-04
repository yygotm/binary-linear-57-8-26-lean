import Binary57.Fibres
import Binary57.SixSupport
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (supp)
open scoped BigOperators Classical
set_option maxRecDepth 4096
variable {n q r : ℕ} {C : BinaryCode n} (D : Chart C q r)

def sectionL := D.coords.toLinearMap.comp (LinearMap.inl F (Word q) (Word r))
def rootL := D.coords.toLinearMap.comp (LinearMap.inr F (Word q) (Word r))

theorem root_range (dim : Module.finrank F (radical C)=r) : D.rootL.range=radical C := by
  have inj : Function.Injective D.rootL := by
    intro x y h
    exact congrArg Prod.snd (D.coords.injective h)
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨u,rfl⟩; exact D.root u
  · rw [LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun,dim]

def quotientPair : DualPair (Word q) where
  toFun a := (Binary60.dotLin (D.sectionL a).val).comp (C.subtype.comp D.sectionL)
  map_add' a b := by
    apply LinearMap.ext
    intro x
    change dot (D.sectionL x).val (D.sectionL (a+b)).val=_
    rw [map_add,Submodule.coe_add,dot_add_right]; rfl
  map_smul' t a := by
    rcases (by decide : ∀ v : F,v=0 ∨ v=1) t with h|h
    · subst t; ext x; simp [Binary60.dotLin,dot]
    · subst t; simp

theorem quotientPair_inj (dim : Module.finrank F (radical C)=r) :
    Function.Injective D.quotientPair := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  have hr : D.sectionL z ∈ radical C := by
    intro y
    obtain ⟨⟨x,u⟩,rfl⟩ := D.coords.surjective y
    have h := map_add D.coords (x,(0:Word r)) ((0:Word q),u)
    change D.coords (x+0,0+u)=_ at h
    simp only [add_zero,zero_add] at h
    rw [h,Submodule.coe_add,dot_add_left]
    have left : dot (D.sectionL x).val (D.sectionL z).val=0 := DFunLike.congr_fun hz x
    have right := D.root u
    have zero : dot (D.sectionL z).val (D.word 0 u).val=0 := right (D.sectionL z)
    change dot (D.sectionL x).val (D.sectionL z).val + dot (D.word 0 u).val (D.sectionL z).val=0
    rw [left,dot_comm,zero,zero_add]
  rw [← D.root_range dim] at hr
  obtain ⟨u,hu⟩ := hr
  exact (congrArg Prod.fst (D.coords.injective hu)).symm

theorem height_on_six {C : BinaryCode 57} {r} (D : Chart C 6 r)
    (ev : ∀ x : C,2 ∣ wt x.val) (dim : Module.finrank F (radical C)=r) :
    8 ≤ (supp (fun z : Word 6 => heightParity (D.word z 0).val)).card := by
  let h := fun z : Word 6 => heightParity (D.sectionL z).val
  change 8 ≤ (supp h).card
  refine six_support (f:=h) ?_ ?_ D.quotientPair (D.quotientPair_inj dim) ?_
  · change degreeLE 4 ((fun y : C => heightParity y.val) ∘ D.sectionL.toAddMonoidHom)
    exact degree_precomp (G:=Word 6) (H:=C) 4 D.sectionL.toAddMonoidHom _ (height_degree ev)
  · change heightParity (D.sectionL 0).val=1
    rw [map_zero]
    unfold heightParity
    rw [show height (0:C).val= -7 by norm_num [height,halfBit]]; decide
  · intro a b c d x
    have e := fourth_polarization ev (D.sectionL a) (D.sectionL b) (D.sectionL c)
      (D.sectionL d) (D.sectionL x)
    simp only [h,diff,map_add]
    simp only [diff] at e
    change _ = dot (D.sectionL b).val (D.sectionL a).val*dot (D.sectionL d).val (D.sectionL c).val +
      dot (D.sectionL c).val (D.sectionL a).val*dot (D.sectionL d).val (D.sectionL b).val +
      dot (D.sectionL d).val (D.sectionL a).val*dot (D.sectionL c).val (D.sectionL b).val
    exact e.trans (by rw [dot_comm (D.sectionL a).val (D.sectionL b).val,
       dot_comm (D.sectionL c).val (D.sectionL d).val,dot_comm (D.sectionL a).val (D.sectionL c).val,
       dot_comm (D.sectionL b).val (D.sectionL d).val,dot_comm (D.sectionL a).val (D.sectionL d).val,
       dot_comm (D.sectionL b).val (D.sectionL c).val])

end Binary57.Chart
