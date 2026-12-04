import Binary57.ResidualFour
import Mathlib.LinearAlgebra.Projection
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

 
structure Chart {n : ℕ} (C : BinaryCode n) (q r : ℕ) where
  coords : (Word q × Word r) ≃ₗ[F] C
  root : ∀ t, coords (0,t) ∈ radical C

theorem exists_chart {n k q r : ℕ} {C : BinaryCode n} (hk : rank C=k)
    (hr : Module.finrank F (radical C)=r) (dim : q+r=k) : Nonempty (Chart C q r) := by
  let R := radical C
  obtain ⟨U,hU⟩ := R.exists_isCompl
  letI : Module.Free F U := Module.Free.of_divisionRing F U
  letI : Module.Free F R := Module.Free.of_divisionRing F R
  let e := Submodule.prodEquivOfIsCompl U R hU.symm
  have fin := e.finrank_eq
  rw [Module.finrank_prod] at fin
  change Module.finrank F R=r at hr
  change Module.finrank F C=k at hk
  have eu : Nonempty (Word q ≃ₗ[F] U) := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (by rw [Module.finrank_fin_fun]; omega)
  have er : Nonempty (Word r ≃ₗ[F] R) := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (by rw [Module.finrank_fin_fun,hr])
  let h := (eu.some.prodCongr er.some).trans e
  refine ⟨⟨h,?_⟩⟩
  intro z
  change ((eu.some 0).val+(er.some z).val) ∈ R
  simp

namespace Chart
variable {n q r : ℕ} {C : BinaryCode n} (D : Chart C q r)

def word (z : Word q) (u : Word r) : C := D.coords (z,u)

def phase (i : Fin n) : Word q →+ F :=
  ((lincol C i).comp (D.coords.toLinearMap.comp (LinearMap.inl F (Word q) (Word r)))).toAddMonoidHom

def restriction (i : Fin n) : Word r →+ F :=
  ((lincol C i).comp (D.coords.toLinearMap.comp (LinearMap.inr F (Word q) (Word r)))).toAddMonoidHom

theorem eval (i : Fin n) (z : Word q) (u : Word r) :
    (D.word z u).val i = D.phase i z + D.restriction i u := by
  have h := map_add D.coords (z,(0:Word r)) ((0:Word q),u)
  change D.coords (z+0,0+u)=_ at h
  simp only [add_zero,zero_add] at h
  exact congrArg (fun c : C => c.val i) h

noncomputable def group (l : Word r →+ F) := Finset.univ.filter (fun i => D.restriction i=l)
noncomputable def signedGroup (l : Word r →+ F) (z : Word q) : ℤ :=
  ∑ i ∈ D.group l, sign (D.phase i z)

theorem phase_inj (hi : Function.Injective (column C)) (l : Word r →+ F) :
    Set.InjOn D.phase (D.group l : Set (Fin n)) := by
  intro i im j jm h
  apply hi; apply AddMonoidHom.ext
  intro c
  obtain ⟨⟨z,u⟩,rfl⟩ := D.coords.surjective c
  change (D.word z u).val i=(D.word z u).val j
  rw [D.eval,D.eval,h,(Finset.mem_filter.mp im).2,(Finset.mem_filter.mp jm).2]

theorem char_pair {G : Type*} [AddCommGroup G] [Fintype G] (A B : G →+ F) :
    ∑ x : G,sign (A x)*sign (B x) = if A=B then (Fintype.card G:ℤ) else 0 := by
  have eq : A+B=0 ↔ A=B := by
    constructor
    · intro h
      exact AddMonoidHom.ext fun x => (by decide : ∀ u v : F,u+v=0 → u=v) _ _ (DFunLike.congr_fun h x)
    · rintro rfl; exact AddMonoidHom.ext fun x => (by decide : ∀ v : F,v+v=0) (A x)
  have h := char_sum (A+B)
  rw [if_congr eq rfl rfl] at h
  simpa only [AddMonoidHom.add_apply,sign_add] using h

theorem signed_power (hi : Function.Injective (column C)) (l : Word r →+ F) :
    ∑ z,(D.signedGroup l z)^2 = (2:ℤ)^q*(D.group l).card := by
  let S := D.group l
  have row (z : Word q) : (D.signedGroup l z)^2 =
      ∑ i ∈ S, ∑ j ∈ S,sign (D.phase i z)*sign (D.phase j z) := by
    simp only [signedGroup,pow_two,Finset.sum_mul,Finset.mul_sum,S]
    exact Finset.sum_comm
  simp_rw [row]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  simp_rw [char_pair]
  have inner (i : Fin n) (im : i ∈ S) :
      (∑ j ∈ S,if D.phase i=D.phase j then (Fintype.card (Word q):ℤ) else 0)=2^q := by
    have eq (j : Fin n) (jm : j∈S) : D.phase i=D.phase j ↔ i=j :=
      ⟨fun h => D.phase_inj hi l im jm h,congrArg _⟩
    calc
      _ = ∑ j ∈ S,if i=j then (Fintype.card (Word q):ℤ) else 0 :=
        Finset.sum_congr rfl fun j jm => if_congr (eq j jm) rfl rfl
      _ = _ := by simp [im,Word,Fintype.card_fun,F]
  rw [Finset.sum_congr rfl inner]
  simp [S,mul_comm]

theorem weight_char (l : Word r →+ F) (z : Word q) :
    2*(∑ u : Word r,(wt (D.word z u).val : ℤ)*sign (l u)) =
    (if l=0 then (n:ℤ)*2^r else 0) - 2^r*D.signedGroup l z := by
  have tab : ∀ b : F,2*(b.val:ℤ)=1-sign b := by decide
  have coord (i : Fin n) (u : Word r) :
      2*(((D.word z u).val i).val:ℤ)*sign (l u) =
        sign (l u) - sign (D.phase i z)*(sign (D.restriction i u)*sign (l u)) := by
    rw [tab,D.eval,sign_add]; ring
  have weight (u : Word r) : 2*((wt (D.word z u).val:ℤ)*sign (l u)) =
      ∑ i : Fin n,(sign (l u)-sign (D.phase i z)*(sign (D.restriction i u)*sign (l u))) := by
    simp only [wt,norm_eq_sum,Nat.cast_sum,Finset.sum_mul,Finset.mul_sum,← mul_assoc]
    exact Finset.sum_congr rfl (fun i _ => by simpa only [mul_assoc] using coord i u)
  rw [Finset.mul_sum]
  simp_rw [weight]
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,char_sum,char_pair]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have card : (Fintype.card (Word r):ℤ)=2^r := by simp [Word,Fintype.card_fun,F]
  rw [card]
  simp only [signedGroup,group,Finset.sum_filter,Finset.mul_sum]
  by_cases h : l=0 <;> simp only [h,ite_true,ite_false,h,ite_self,mul_zero]
  all_goals congr 1 <;> first | rfl | (apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring) | ring

end Chart
end Binary57
