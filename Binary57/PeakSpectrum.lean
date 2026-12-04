import Binary57.FrameCharacter
import Binary57.TwoAtoms
import Binary60.AffineSlice
namespace Binary57
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

theorem walsh_move {n} (h : Word n → ℤ) (a ξ : Word n) :
    walsh (fun x => h (x+a)) ξ=walsh h ξ*sign (dot ξ a) := by
  have shift := Equiv.sum_comp (Equiv.addRight a) (fun u : Word n => h u*sign (dot ξ u))
  change (∑ x,h (x+a)*sign (dot ξ (x+a)))=walsh h ξ at shift
  rw [←shift,Finset.sum_mul]; unfold walsh
  simp_rw [dot_add_right,sign_add]
  have sq : sign (dot ξ a)*sign (dot ξ a)=1 := (by decide : ∀ t : F,sign t*sign t=1) _
  simp [mul_assoc,sq]

theorem affine_walsh {n} {f : Word n → F} (af : degreeLE 1 f) :
    ∃ l : Word n,∀ ξ : Word n,ξ≠0 →
        2*walsh (fun x => ((f x).val:ℤ)) ξ=if ξ=l then -(2:ℤ)^n*sign (f 0) else 0 := by
  obtain ⟨l,rep⟩ := Binary60.affine_character af
  refine ⟨l,fun ξ nz => ?_⟩
  have row (x : Word n) : 2*((f x).val:ℤ)*sign (dot ξ x)=sign (dot x ξ)-
      sign (f 0)*sign (dot x (l+ξ)) := by
    rw [rep x,dot_comm ξ x,dot_add_right,show ∀ t : F,2*(t.val:ℤ)=1-sign t by decide]; simp only [sign_add]; ring
  simp only [walsh,Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_congr rfl (fun x _ => row x),Finset.sum_sub_distrib,←Finset.mul_sum,
    char_orthogonal,char_orthogonal,if_neg nz]
  simp only [add_eq_zero_iff_eq]
  by_cases e : l=ξ
  · subst ξ; simp [mul_comm]
  · simp [e,Ne.symm e]

 

theorem affine_ten {T : Word 4 → ℤ} (nn : ∀ x,0≤T x) (total : ∑ x,T x=10)
    (af : degreeLE 1 (fun x => ((T x):F))) (non : ∃ x,((T x):F)≠0) :
    ∃ l : Word 4,∀ ξ : Word 4,ξ≠0 → ξ≠l → |walsh T ξ|=2 := by
  let h (x : Word 4) : F := (T x:F)
  obtain ⟨l,rep⟩ := Binary60.affine_character af
  have alt : l≠0 := by
    intro z; rw [z] at rep
    obtain ⟨p,hp⟩ := non
    have all (u) : h u=1 := by
      have e := rep u; have e' := rep p; simp only [dot,Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_add] at e e'
      exact (by decide : ∀ t : F,t≠0 → t=1) _ (fun z => hp ((e'.trans e.symm).trans z))
    have low := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => show (1:ℤ)≤T u by
      have e := all u; change ((T u):F)=1 at e; have := nn u
      by_contra! small
      have zero : T u=0 := by omega
      rw [zero,Int.cast_zero] at e
      exact zero_ne_one e)
    rw [total] at low; simp [show Fintype.card (Word 4)=16 by decide] at low
  have sg : ∑ x,sign (h x)=0 := by
    have eq (x) : sign (h x)=sign (dot x l)*sign (h 0) := by rw [←sign_add]; exact congrArg sign (rep x)
    rw [Finset.sum_congr rfl (fun x _ => eq x)]; rw [←Finset.sum_mul,char_orthogonal,if_neg alt,zero_mul]
  have eh (x) : sign (h x)=1-2*((h x).val:ℤ) := (by decide : ∀ t : F,sign t=1-2*(t.val:ℤ)) _
  simp_rw [eh] at sg; rw [Finset.sum_sub_distrib,←Finset.mul_sum] at sg
  simp only [Finset.sum_const,Finset.card_univ,show Fintype.card (Word 4)=16 by decide,nsmul_eq_mul,mul_one] at sg
  let k := fun x => T x/2
  have split (x) : T x=(h x).val+2*k x := by
    have mod := ZMod.val_intCast (n:=2) (T x)
    dsimp only [h,k]; omega
  have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => split x)
  rw [total,Finset.sum_add_distrib,←Finset.mul_sum] at sum
  have mass : ∑ x,k x=1 := by omega
  obtain ⟨p,point⟩ := two_atoms (fun x => 2*k x) (fun x => by dsimp [k]; have := nn x; omega)
    (by rw [←Finset.mul_sum,mass]; decide)
  obtain ⟨t,eq⟩ := point
  have pt : p=t := by
    by_contra ne
    have e := eq p; simp [atom,ne,Ne.symm ne] at e; omega
  subst t
  have eqk (x) : k x=atom p x := by have e := eq x; omega
  obtain ⟨m,why⟩ := affine_walsh af
  refine ⟨m,fun ξ nz ne => ?_⟩
  have w := why ξ nz; rw [if_neg ne] at w
  change 2*walsh (fun x => ((h x).val:ℤ)) ξ=0 at w
  have eqW : walsh T ξ=walsh (fun x => ((h x).val:ℤ)) ξ + 2*sign (dot ξ p) := by
    unfold walsh
    conv_lhs => enter [2,x,1]; rw [split x,eqk]
    simp only [add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum,atom,ite_mul,one_mul,zero_mul]
    simp
  have v := (by decide : ∀ t : F,sign t=1 ∨ sign t= -1) (dot ξ p)
  have v0 : walsh (fun x => ((h x).val:ℤ)) ξ=0 := by omega
  rw [eqW,v0,zero_add]; rcases v with one|neg
  · rw [one]; decide
  · rw [neg]; decide
end Binary57
