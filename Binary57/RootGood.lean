import Binary57.ExceptionalUnique
import Binary57.RootPlaneOne
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192

def Exceptional {C : BinaryCode 57} (p : Fin 57) (c:C) : Prop := wt c.val=26 ∧
  ∃ e d:C,wt e.val=44 ∧ wt d.val=42 ∧ e+d=c ∧ e.val p=0 ∧ d.val p=0
def Good {C : BinaryCode 57} (p : Fin 57) (c:C) : Prop :=
  (wt c.val=30 ∨ wt c.val=38) ∧ ∀ x:C,x.val p=0 → heightParity (x+c).val=heightParity x.val

theorem exception_unique {C : BinaryCode 57} (hd : HasMinDistanceAtLeast C 26)
    {p p':Fin 57} {c c':C} (first : Exceptional p c) (second : Exceptional p' c') : p=p' ∧ c=c' := by
  obtain ⟨cw,e,d,ew,dw,s,ep,dp⟩ := first
  obtain ⟨cw',e',d',ew',dw',s',ep',dp'⟩ := second
  have same := no_other_high hd ew dw cw s ep dp e' ew'
  subst e'; have col := unique_column hd ew dw cw s ep dp dw' cw' s' ep' dp'
  subst p'; refine ⟨rfl,?_⟩
  have za := single_zero ew dw cw s ep dp
  have zb := single_zero ew dw' cw' s' ep' dp'
  have agree : outsideL e (d+d')=0 := by
    funext i; have ei := (Finset.mem_filter.mp i.property).2
    change d.val i.val+d'.val i.val=0
    by_cases q : i.val=p
    · rw [q,dp,dp',add_zero]
    · have a := (Binary60.Low.bitCases (d.val i.val)).resolve_left (fun z => q (za _ ei z))
      have b := (Binary60.Low.bitCases (d'.val i.val)).resolve_left (fun z => q (zb _ ei z))
      rw [a,b]; decide
  have nz : e≠0 := by rintro rfl; simp [wt] at ew
  rcases (outside_ker hd e nz (by omega) _).mp agree with z|alt
  · have eq := Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg Subtype.val z))
    rw [←s,←s',show d=d' from eq]
  · have dc : d'=c := by rw [←s,←alt]; apply Subtype.ext; funext i; exact (by decide : ∀ a b:F,b=(a+b)+a) _ _
    rw [dc] at dw'; omega

end Binary57.Marks

namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C : BinaryCode 57} (D : Chart C 6 2)

theorem root_add (z:Word 6) (u v:Word 2) : D.word z (u+v)=D.word z u+D.word 0 v := by
  unfold word; rw [←map_add]; simp

theorem nonsingular_fibre_good (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (top : ∀ x:C,wt x.val≤44) (ub : delta C≠128) (p:Fin 57) (z:Word 6)
    (represents : ∀ x:C,dot x.val (D.word z 0).val=x.val p) (ns : D.qBase z=1) :
    ∀ u:Word 2,Good p (D.word z u) := by
  have repr (u:Word 2) (x:C) : dot x.val (D.word z u).val=x.val p := by
    have e := D.root_add z 0 u; rw [zero_add] at e
    rw [e,Submodule.coe_add,dot_add_right,show dot x.val (D.word 0 u).val=0 from D.root u x,add_zero,represents]
  have ns' u := (D.q_descends hk ev ub z u).trans ns
  have choice (u:Word 2) : Exceptional p (D.word z u) ∨ Good p (D.word z u) :=
    pair_at_mark hk hd ev hf hi top p _ (repr u) (ns' u)
  intro u
  rcases choice u with bad|good
  · exfalso
    have off (v:Word 2) (ne:v≠u) : Good p (D.word z v) := (choice v).resolve_left (fun ex =>
      ne (congrArg Prod.snd (D.coords.injective (exception_unique hd ex bad).2)))
    have val (v:Word 2) : (D.word z v).val p=0 := by
      rw [←repr v,dot,←overlap_mod,overlap_self]
      exact (ZMod.natCast_eq_zero_iff _ 2).mpr (ev _)
    let a := D.word z (u+r01); let b := D.word z (u+r10); let c := D.word z (u+r11)
    have g1 : Good p a := off _ ((by decide : ∀ x:Word 2,x+r01≠x) _)
    have g2 : Good p b := off _ ((by decide : ∀ x:Word 2,x+r10≠x) _)
    have g3 : Good p c := off _ ((by decide : ∀ x:Word 2,x+r11≠x) _)
    have eq : a+b+c=D.word z u := by
      change D.coords _+D.coords _+D.coords _=D.coords _
      rw [←map_add,←map_add]; apply congrArg D.coords; apply Prod.ext
      · change z+z+z=z; funext i; exact (by decide : ∀ v:F,v+v+v=v) _
      · exact (by decide : ∀ x:Word 2,x+r01+(x+r10)+(x+r11)=x) _
    have from1 := g1.2 0 rfl
    have from2 := g2.2 a (val _)
    have from3 := g3.2 (a+b) (by change (D.word z _).val p+(D.word z _).val p=0; rw [val,val,add_zero])
    rw [zero_add] at from1; rw [eq] at from3
    have ff : heightParity (D.word z u).val=heightParity (0:C).val := from3.trans (from2.trans from1)
    have w := bad.1
    rw [show heightParity (0:C).val=1 by norm_num [heightParity,height,halfBit]; decide] at ff
    unfold heightParity height halfBit at ff
    change hammingNorm (D.word z u).val=26 at w
    rw [w] at ff; revert ff; decide
  · exact good

end Binary57.Chart
