import Binary57.QuarticMask
import Binary57.LiftBudget
namespace Binary57.Cost.Aligned
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (addDeg monoDegBound)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
variable {C : BinaryCode 57} {c : C} {i : Fin 9} (A : Aligned c i)

theorem projected_pairing (ev : ∀ x : C,2∣wt x.val) (u v : Word 7) :
    dot (A.K u).val (A.K v).val=A.Q (bitSplit (u+v)).1+A.Q (bitSplit u).1+A.Q (bitSplit v).1+A.Q 0 := by
  have eq := halfBit_add ev (A.K u) (A.K v)
  rw [←map_add,A.form,A.form,A.form] at eq
  simp only [map_add,Prod.fst_add,Prod.snd_add] at eq ⊢
  rcases n_values i with w|w
  · rw [A.zero w]
    simp only [w,show ¬48=46 by decide,false_and,ite_false,add_zero] at eq
    exact (by decide : ∀ a b c d : F,a=b+c+d → d=a+b+c+0) _ _ _ _ eq
  · simp only [w,true_and] at eq
    exact (by decide : ∀ a b c o x y d : F,
      a+(if x+y=0 then o else 0)=(b+(if x=0 then o else 0))+(c+(if y=0 then o else 0))+d →
      d=a+b+c+o) _ _ _ _ _ _ _ eq

theorem unit_pairing (ev : ∀ x : C,2∣wt x.val) {q : Nat}
    (mask : ∀ t : Fin 64,fieldBit (q.testBit t.val)=A.Q (unpack t.val)) (a b : Fin 7) :
    dot (A.K (unit a)).val (A.K (unit b)).val=fieldBit (polar q (axisMask a) (axisMask b)) := by
  have ax := (by decide +kernel : ∀ a : Fin 7,(bitSplit (unit a)).1=unpack (axisMask a)) 
  have ax2 := (by decide +kernel : ∀ a b : Fin 7,(bitSplit (unit a+unit b)).1=unpack (axisMask a ^^^ axisMask b))
  have less (a b : Fin 7) := (by decide : ∀ a b : Fin 7,axisMask a<64 ∧ (axisMask a ^^^ axisMask b)<64) a b
  have lift (x : Nat) (hx : x<64) : A.Q (unpack x)=fieldBit (q.testBit x) := (mask ⟨x,hx⟩).symm
  have z : A.Q 0=fieldBit (q.testBit 0) := (show (unpack 0 : Word 6)=0 by decide) ▸ lift 0 (by decide)
  rw [A.projected_pairing ev,ax2,ax,ax,lift _ (less _ _).2,lift _ (less a a).1,lift _ (less b b).1,z]
  simp only [polar,bit_add]; ring

theorem section_cubic (ev : ∀ x : C,2∣wt x.val) {q : Nat}
    (mask : ∀ t : Fin 64,fieldBit (q.testBit t.val)=A.Q (unpack t.val)) :
    degreeLE 3 (fun x => heightParity (A.K x).val+bitpoly q x) := by
  let f : Word 7 → F := (fun y : C => heightParity y.val) ∘ A.K.toAddMonoidHom
  have hd : degreeLE 4 (fun y : C => heightParity y.val) := height_degree ev
  have degree : degreeLE 4 f := degree_precomp (G:=Word 7) (H:=C) 4 A.K.toAddMonoidHom (fun y : C => heightParity y.val) hd
  change degreeLE 3 (fun x => f x+bitpoly q x)
  refine degree_three (f:=fun x => f x+bitpoly q x) (addDeg 4 degree (bitpoly_degree q)) (fun t st => ?_)
  have rep : t.der f=fieldBit (t.pf q) := by
    have eq := fourth_polarization ev (A.K (unit t.a)) (A.K (unit t.b)) (A.K (unit t.c)) (A.K (unit t.d)) 0
    have compose : t.der f=diff (A.K (unit t.d)) (diff (A.K (unit t.c)) (diff (A.K (unit t.b))
        (diff (A.K (unit t.a)) (fun y : C => heightParity y.val)))) 0 := by
      simp only [Four.der,f,Function.comp_apply,diff,map_add,map_zero,LinearMap.toAddMonoidHom_coe]
    rw [compose,eq]
    simp only [A.unit_pairing ev mask,Four.pf,bit_add]
    have mul (a b : Bool) : fieldBit (a && b)=fieldBit a*fieldBit b := by cases a <;> cases b <;> decide
    simp only [mul]
  have sum : t.der (fun x => f x+bitpoly q x)=t.der f+t.der (bitpoly q) := by simp only [Four.der,diff]; ring
  rw [sum,rep,bitpoly_der q t st,CharTwo.add_self_eq_zero]

end Binary57.Cost.Aligned
