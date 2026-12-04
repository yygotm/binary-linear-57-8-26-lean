import Binary57.ChartSupport
import Binary57.WeightBounds
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical

theorem sign_sum_zeros {X : Type*} [Fintype X] (f : X → F) :
    ∑ x,sign (f x)=2*((Finset.univ.filter (fun x => f x=0)).card:ℤ)-Fintype.card X := by
  have pt (x : X) : sign (f x) = 2*(if f x=0 then (1:ℤ) else 0)-1 := by
    by_cases hz : f x=0 <;> simp [sign,hz]
  simp_rw [pt]; rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter]
  simp

theorem code_sign {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x : C,2 ∣ wt x.val) :
    ∑ x : C,sign (halfBit x.val)=2*(delta C:ℤ)-256 := by
  have iff0 (x : C) : halfBit x.val=0 ↔ 4 ∣ wt x.val := by
    unfold halfBit; rw [ZMod.natCast_eq_zero_iff]
    change 2 ∣ hammingNorm x.val/2 ↔ 4 ∣ hammingNorm x.val
    have he := ev x; change 2 ∣ hammingNorm x.val at he; omega
  simpa only [iff0,delta,wt,card8 hk,Nat.cast_ofNat] using sign_sum_zeros (fun x : C => halfBit x.val)

theorem singular_radical_of_unbalanced {C : BinaryCode 57} (hk : rank C=8)
    (ev : ∀ x : C,2 ∣ wt x.val) (ub : delta C≠128) {c : C} (hr : c∈radical C) :
    halfBit c.val=0 := by
  by_contra h
  have neg : sign (halfBit c.val)= -1 := by simp [sign,h]
  have e := Equiv.sum_comp (Equiv.addRight c) (fun x : C => sign (halfBit x.val))
  change (∑ x : C,sign (halfBit (x+c).val))=_ at e
  have point (x : C) : sign (halfBit (x+c).val)= -sign (halfBit x.val) := by
    rw [halfBit_add ev,hr x,add_zero,sign_add,neg,mul_neg_one]
  simp_rw [point] at e
  rw [Finset.sum_neg_distrib] at e
  rw [code_sign hk ev] at e; omega

namespace Chart
variable {C : BinaryCode 57} (D : Chart C 4 4)

def q (z : Word 4) : F := halfBit (D.sectionL z).val

theorem q_zero : D.q 0=0 := by simp [q,halfBit]
theorem q_add (ev : ∀ x : C,2 ∣ wt x.val) (x y : Word 4) :
    D.q (x+y)=D.q x+D.q y+D.quotientPair y x := by
  simp only [q,map_add,halfBit_add ev]; rfl

theorem q_fibre (hk : rank C=8) (ev : ∀ x : C,2 ∣ wt x.val) (ell : delta C=96)
    (z u : Word 4) : halfBit (D.word z u).val=D.q z := by
  have h := map_add D.coords (z,(0:Word 4)) ((0:Word 4),u)
  change D.coords (z+0,0+u)=_ at h
  simp only [add_zero,zero_add] at h
  unfold word
  rw [h,halfBit_add ev,D.root u,singular_radical_of_unbalanced hk ev (by omega) (D.root u),add_zero,add_zero]
  rfl

theorem sign_q (hk : rank C=8) (ev : ∀ x : C,2 ∣ wt x.val) (ell : delta C=96) :
    ∑ z,sign (D.q z)= -4 := by
  have h := D.coords.toEquiv.sum_comp (fun x : C => sign (halfBit x.val))
  rw [Fintype.sum_prod_type,code_sign hk ev,ell] at h
  change (∑ z,∑ u,sign (halfBit (D.word z u).val))=_ at h
  simp_rw [D.q_fibre hk ev ell] at h
  simp only [Finset.sum_const,Finset.card_univ,show Fintype.card (Word 4)=16 by decide,nsmul_eq_mul,← Finset.mul_sum] at h
  norm_num1 at h; omega

noncomputable def framePoints := (Finset.univ.filter (fun z => D.q z=0)).erase 0

theorem frame_card (hk : rank C=8) (ev : ∀ x : C,2 ∣ wt x.val) (ell : delta C=96) : D.framePoints.card=5 := by
  have h := D.sign_q hk ev ell
  rw [sign_sum_zeros,show Fintype.card (Word 4)=16 by decide] at h
  unfold framePoints; rw [Finset.card_erase_of_mem (by simp [D.q_zero])]; omega

theorem frame_pair (hk : rank C=8) (ev : ∀ x : C,2 ∣ wt x.val) (ell : delta C=96)
    (dim : Module.finrank F (radical C)=4) {a b : Word 4} (ha : a∈D.framePoints)
    (hb : b∈D.framePoints) (hne : a≠b) : D.quotientPair a b=1 := by
  obtain ⟨an,az⟩ := Finset.mem_erase.mp ha
  obtain ⟨bn,bz⟩ := Finset.mem_erase.mp hb
  have aq := (Finset.mem_filter.mp az).2
  have bq := (Finset.mem_filter.mp bz).2
  let P := D.quotientPair a
  have pn : P.toAddMonoidHom≠0 := by
    intro e; apply an; apply D.quotientPair_inj dim
    rw [map_zero]; exact LinearMap.ext fun x => DFunLike.congr_fun e x
  have ps := char_sum P.toAddMonoidHom
  rw [if_neg pn] at ps
  let S := Finset.univ.filter (fun x => D.q x=0 ∧ P x=0)
  have row (x : Word 4) : 4*(if x∈S then (1:ℤ) else 0) =
      1+sign (D.q x)+sign (P x)+sign (D.q (x+a)) := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,D.q_add ev,aq,add_zero]
    exact (by decide : ∀ u v : F,4*(if u=0 ∧ v=0 then (1:ℤ) else 0)=1+sign u+sign v+sign (u+v)) _ _
  have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => row x)
  have trans := Equiv.sum_comp (Equiv.addRight a) (fun x => sign (D.q x))
  change (∑ x,sign (D.q (x+a)))=_ at trans
  change (∑ x,sign (P x))=0 at ps
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,trans,ps,D.sign_q hk ev ell,Finset.sum_const,
    Finset.card_univ,show Fintype.card (Word 4)=16 by decide,nsmul_eq_mul,mul_one] at eq
  have card : S.card=2 := by
    simp only [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter] at eq
    omega
  have aa : P a = 0 := by
    have h := D.q_add ev a a
    rw [show a+a=0 by ext i; exact (by decide : ∀ t : F,t+t=0) _,D.q_zero,aq] at h
    simpa [P] using h.symm
  have sub : ({0,a}:Finset (Word 4)) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp [S,aq,aa,D.q_zero]
  have eqS := Finset.eq_of_subset_of_card_le sub (by rw [card]; simp [Ne.symm an])
  by_contra no
  have zero : P b=0 := (by decide : ∀ t : F,t≠1 → t=0) _ no
  have mem : b∈S := by simp [S,bq,zero]
  rw [← eqS] at mem
  simp [bn,Ne.symm hne] at mem

end Chart
end Binary57
