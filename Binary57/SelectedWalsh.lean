import Binary57.EllipticChart
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
namespace Marks

def polarMap {n} (C : BinaryCode n) : C →ₗ[F] Module.Dual F C where
  toFun z := (Binary60.dotLin z.val).comp C.subtype
  map_add' z t := by ext x; exact dot_add_right _ _ _
  map_smul' a z := by
    rcases (by decide : ∀ a : F,a=0 ∨ a=1) a with rfl|rfl
    · ext; simp [Binary60.dotLin,dot]
    · simp

theorem polar_ker {n} (C : BinaryCode n) : (polarMap C).ker=radical C := by
  apply le_antisymm
  · intro z hz x; exact DFunLike.congr_fun (LinearMap.mem_ker.mp hz) x
  · intro z hz; exact LinearMap.ext (fun x => hz x)

theorem polar_range {n} (C : BinaryCode n) : (polarMap C).range=(radical C).dualAnnihilator := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨z,rfl⟩; apply (Submodule.mem_dualAnnihilator _).mpr; intro x hx
    change dot x.val z.val=0; rw [dot_comm]; exact hx z
  · have a := (polarMap C).finrank_range_add_finrank_ker
    have b := Subspace.finrank_add_finrank_dualAnnihilator_eq (radical C)
    rw [polar_ker] at a; omega

def marked {n} (C : BinaryCode n) (i : Fin n) : Prop := ∀ x∈radical C,x.val i=0

theorem represents {n} {C : BinaryCode n} {i : Fin n} (h : marked C i) :
    ∃ z : C,polarMap C z=lincol C i := by
  change lincol C i∈(polarMap C).range
  rw [polar_range]; exact (Submodule.mem_dualAnnihilator _).mpr h

noncomputable def rep {n} (C : BinaryCode n) (i : Fin n) : C :=
  if h : marked C i then Classical.choose (represents h) else 0

theorem rep_at {n} {C : BinaryCode n} {i : Fin n} (h : marked C i) (x : C) :
    dot x.val (rep C i).val=x.val i := by
  unfold rep; rw [dif_pos h]
  exact DFunLike.congr_fun (Classical.choose_spec (represents h)) x

def chi {n} {C : BinaryCode n} (x : C) := sign (halfBit x.val)
noncomputable def gamma (C : BinaryCode 57) : ℤ := 2*(delta C:ℤ)-256
noncomputable def selected {n} (C : BinaryCode n) := Finset.univ.filter (marked C)
noncomputable def lambda {n} {C : BinaryCode n} (c : C) : ℤ :=
  ∑ i∈selected C,chi (rep C i)*sign (c.val i)

theorem weighted_column {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val)
    (ub : delta C≠128) (i : Fin 57) :
    (∑ x : C,sign (x.val i)*chi x)=if marked C i then gamma C*chi (rep C i) else 0 := by
  split_ifs with m
  · let p := rep C i
    have row (x : C) : sign (x.val i)*chi x=chi (x+p)*chi p := by
      unfold chi; rw [halfBit_add ev,rep_at m]
      exact (by decide : ∀ a b c:F,sign c*sign a=sign (a+b+c)*sign b) _ _ _
    simp_rw [row]; rw [←Finset.sum_mul,show (∑ x:C,chi (x+p))=∑ x:C,chi x from Equiv.sum_comp (Equiv.addRight p) chi]
    exact congrArg (·*chi p) (code_sign hk ev)
  · unfold marked at m; push_neg at m
    obtain ⟨v,hv,nv⟩ := m
    have v1 := (Binary60.Low.bitCases (v.val i)).resolve_left nv
    have same (x : C) : chi (x+v)=chi x := by
      unfold chi; rw [halfBit_add ev,singular_radical_of_unbalanced hk ev ub hv,hv x,add_zero,add_zero]
    let h (x : C) := sign (x.val i)*chi x
    have eq (x : C) : h (x+v)= -h x := by
      dsimp only [h]; rw [same]; change sign (x.val i+v.val i)*chi x=_
      rw [v1,sign_add,show sign (1:F)= -1 by decide]; ring
    have tr := Equiv.sum_comp (Equiv.addRight v) h
    change (∑ x : C,h (x+v))=∑ x,h x at tr
    simp_rw [eq] at tr; rw [Finset.sum_neg_distrib] at tr
    change (∑ x : C,h x)=0; omega

theorem shifted_column {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val)
    (ub : delta C≠128) (c : C) (i : Fin 57) :
    (∑ x : C,sign (x.val i)*chi (x+c))=
    if marked C i then gamma C*(chi (rep C i)*sign (c.val i)) else 0 := by
  let h (x : C) := sign (x.val i)*chi x
  have eq (x : C) : sign (x.val i)*chi (x+c)=h (x+c)*sign (c.val i) := by
    dsimp only [h]; change _=sign (x.val i+c.val i)*_*_
    rw [sign_add]; have b : sign (c.val i)*sign (c.val i)=1 := (by decide : ∀ a:F,sign a*sign a=1) _
    linear_combination -(sign (x.val i)*chi (x+c))*b
  simp_rw [eq]; rw [←Finset.sum_mul,show (∑ x:C,h (x+c))=∑ x:C,h x from Equiv.sum_comp (Equiv.addRight c) h]
  change (∑ x : C,sign (x.val i)*chi x)*_=_
  rw [weighted_column hk ev ub]; split_ifs <;> ring

theorem correlation {C : BinaryCode 57} (ev : ∀ x : C,2∣wt x.val) {c : C} (nr : c∉radical C) :
    ∑ x : C,chi x*chi (x+c)=0 := by
  let l := (polarMap C c).toAddMonoidHom
  have ne : l≠0 := by intro e; exact nr (fun x => DFunLike.congr_fun e x)
  have row (x : C) : chi x*chi (x+c)=chi c*sign (l x) := by
    unfold chi; rw [halfBit_add ev]
    exact (by decide : ∀ a b t:F,sign a*sign (a+b+t)=sign b*sign t) _ _ _
  simp_rw [row]; rw [←Finset.mul_sum,char_sum l,if_neg ne,mul_zero]

theorem height_transform {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val)
    (ub : delta C≠128) (c : C) (nr : c∉radical C) :
    8*(∑ x : C,height x.val*chi (x+c))=gamma C*(3-lambda c) := by
  have sw : (∑ x : C,chi (x+c))=gamma C :=
    (Equiv.sum_comp (Equiv.addRight c) chi).trans (code_sign hk ev)
  have sums := Finset.sum_congr (s₁:=Finset.univ) rfl (fun (i : Fin 57) _ => shifted_column hk ev ub c i)
  rw [Finset.sum_comm] at sums
  rw [←Finset.sum_filter] at sums
  change _=∑ i∈selected C,gamma C*_ at sums
  rw [←Finset.mul_sum] at sums
  change (∑ x : C,∑ i : Fin 57,sign (x.val i)*chi (x+c))=gamma C*lambda c at sums
  have point (x : C) : 8*(height x.val*chi (x+c))=3*chi (x+c)-
      (∑ i : Fin 57,sign (x.val i)*chi (x+c))-2*(chi x*chi (x+c)) := by
    rw [←Finset.sum_mul]
    have sig := signed_univ (x:=x.val)
    have bit : 2*((halfBit x.val).val:ℤ)=1-chi x := (by decide : ∀ b:F,2*(b.val:ℤ)=1-sign b) _
    have h := four_height (ev x)
    change (∑ i : Fin 57,sign (x.val i))=57-2*(wt x.val:ℤ) at sig
    linear_combination 2*(chi (x+c))*h + 2*(chi (x+c))*bit + (chi (x+c))*sig
  have all := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => point x)
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib] at all
  rw [sw,sums,correlation ev nr] at all; linarith
end Marks
end Binary57
