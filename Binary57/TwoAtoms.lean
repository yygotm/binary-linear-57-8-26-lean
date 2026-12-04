import Binary57.FrameFull
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096

def atom {X : Type*} [DecidableEq X] (a x : X) : ℤ := if x=a then 1 else 0

private theorem one_atom {X : Type*} [Fintype X] [DecidableEq X] (f : X → ℤ)
    (nn : ∀ x,0≤f x) (one : ∑ x,f x=1) : ∃ a,∀ x,f x=atom a x := by
  obtain ⟨a,pos⟩ : ∃ a,0<f a := by
    by_contra! no; have z (x : X) : f x=0 := le_antisymm (no _) (nn _)
    simp [z] at one
  have cut := Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ a)
  have rest := Finset.sum_nonneg (s:=Finset.univ.erase a) (fun x _ => nn x)
  have zero : ∑ x ∈ Finset.univ.erase a,f x=0 := by omega
  refine ⟨a,fun x => ?_⟩
  by_cases e : x=a
  · subst x; simp [atom]; omega
  · simpa [atom,e] using (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => nn u)).mp zero x
      (Finset.mem_erase.mpr ⟨e,Finset.mem_univ x⟩)

 
theorem two_atoms {X : Type*} [Fintype X] [DecidableEq X] (f : X → ℤ)
    (nn : ∀ x,0≤f x) (two : ∑ x,f x=2) : ∃ a b,∀ x,f x=atom a x+atom b x := by
  obtain ⟨a,pos⟩ : ∃ a,0<f a := by
    by_contra! no; have z (x : X) : f x=0 := le_antisymm (no _) (nn _)
    simp [z] at two
  let h := fun x => f x-atom a x
  have low (x : X) : 0≤h x := by
    by_cases eq : x=a
    · subst x; simp [h,atom]; omega
    · simpa [h,atom,eq] using nn x
  have sum : ∑ x,h x=1 := by simp [h,Finset.sum_sub_distrib,atom,two]
  obtain ⟨b,hb⟩ := one_atom h low sum
  refine ⟨a,b,fun x => ?_⟩
  have := hb x; dsimp [h] at this; omega

namespace Chart
variable {C : BinaryCode 57} (D : Chart C 4 4)

theorem atoms_on_frame (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96) (top : ∀ x : C,wt x.val≤48)
    (m : (D.group 0).card=0) (z : D.framePoints) :
    ∃ a b,∀ x,D.fibreH z.val x=atom a x+atom b x := by
  obtain ⟨nz,p⟩ := Finset.mem_erase.mp z.property
  have q := (Finset.mem_filter.mp p).2
  exact two_atoms _ (fun u => (D.height_bounds_frame hk hd ev ell top
    (fun e => nz (congrArg Prod.fst e)) (u:=u)).1) (by rw [D.full_height_sums hk ev ell m,if_pos q])

theorem diff_character (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96)
    {z a b : Word 4} (rep : ∀ x,D.fibreH z x=atom a x+atom b x) (ξ : Word 4) (ne : ξ≠0) :
    ((D.group (dotHom ξ)).card%2=1 ↔ dot ξ (a+b)=0) := by
  let l := dotHom ξ
  have tr := D.walsh_height hk ev ell z ξ ne
  have tr' : sign (dot ξ a)+sign (dot ξ b)= -2*D.signedGroup l z := by
    simpa [walsh,rep,atom,add_mul,Finset.sum_add_distrib,ite_mul] using tr
  have sg (v : F) : sign v=1-2*(v.val:ℤ) := (by decide : ∀ t : F,sign t=1-2*(t.val:ℤ)) _
  have s : D.signedGroup l z=((D.group l).card:ℤ)-2*∑ i ∈ D.group l,((D.phase i z).val:ℤ) := by
    simp [signedGroup,sg,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [s] at tr'
  rw [dot_add_right,show ∀ a b : F,a+b=0 ↔ sign a=sign b by decide]
  change (D.group l).card%2=1 ↔ _
  rcases (by decide : ∀ b : F,b=0 ∨ b=1) (dot ξ a) with v|v <;>
    rcases (by decide : ∀ b : F,b=0 ∨ b=1) (dot ξ b) with w|w <;>
    rw [v,w] at tr' ⊢ <;> norm_num [sign] at tr' ⊢ <;> omega

theorem common_difference (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96) (top : ∀ x : C,wt x.val≤48)
    (m : (D.group 0).card=0) : ∃ v : Word 4,∀ z : D.framePoints,
      ∃ a b,a+b=v ∧ ∀ x,D.fibreH z.val x=atom a x+atom b x := by
  obtain ⟨z0,hz⟩ := Finset.card_pos.mp (show 0<D.framePoints.card by rw [D.frame_card hk ev ell]; decide)
  obtain ⟨a,b,rep⟩ := D.atoms_on_frame hk hd ev ell top m ⟨z0,hz⟩
  refine ⟨a+b,fun z => ?_⟩
  obtain ⟨i,j,r⟩ := D.atoms_on_frame hk hd ev ell top m z
  refine ⟨i,j,?_,r⟩
  funext k
  let ξ : Word 4 := Pi.single k (1:F)
  have nz : ξ≠0 := by intro h; have g := congrFun h k; simp [ξ] at g
  have eq := (D.diff_character hk ev ell r ξ nz).symm.trans (D.diff_character hk ev ell rep ξ nz)
  have dots (x : Word 4) : dot ξ x=x k := by simp [ξ,dot,Pi.single_apply,ite_mul]
  rw [dots,dots] at eq
  exact (by decide : ∀ u v : F,(u=0 ↔ v=0) → u=v) _ _ eq
end Chart
end Binary57
