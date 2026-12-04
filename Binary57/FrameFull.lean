import Binary57.FrameSums
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096
variable {C : BinaryCode 57} (D : Chart C 4 4)

def fibreH (z u : Word 4) : ℤ := height (D.word z u).val

theorem fibre_height (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96)
    (z u : Word 4) : 4*D.fibreH z u=(wt (D.word z u).val:ℤ)-28+2*(D.q z).val := by
  rw [← D.q_fibre hk ev ell z u]; exact four_height (ev _)

theorem height_sum_frame (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96)
    (z : Word 4) :
    ∑ u,D.fibreH z u=2-2*(D.group 0).card+4*D.constCount z+8*(D.q z).val := by
  have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _ => D.fibre_height hk ev ell z u)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,D.fibre_sum] at s
  simp only [Finset.sum_const,Finset.card_univ,show Fintype.card (Word 4)=16 by decide,nsmul_eq_mul] at s
  omega

theorem walsh_height (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96)
    (z ξ : Word 4) (nz : ξ≠0) :
    walsh (D.fibreH z) ξ = -2*D.signedGroup (dotHom ξ) z := by
  have ne : dotHom ξ≠0 := fun h => nz ((dotHom_eq_zero _).mp h)
  have wh := D.weight_char (dotHom ξ) z
  rw [if_neg ne] at wh
  have ch := char_sum (dotHom ξ)
  rw [if_neg ne] at ch
  have point (u : Word 4) : 4*(D.fibreH z u*sign (dotHom ξ u)) =
      (wt (D.word z u).val:ℤ)*sign (dotHom ξ u) +
      (-28+2*((D.q z).val:ℤ))*sign (dotHom ξ u) := by
    linear_combination sign (dotHom ξ u)*D.fibre_height hk ev ell z u
  have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _ => point u)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,ch,mul_zero,add_zero] at s
  have sym : walsh (D.fibreH z) ξ = ∑ u,D.fibreH z u*sign (dotHom ξ u) := by
    unfold walsh; exact Finset.sum_congr rfl (fun u _ => by rw [dot_comm]; rfl)
  rw [sym]; norm_num1 at wh; omega

theorem height_bounds_frame (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96) (top : ∀ x : C,wt x.val≤48)
    {z u : Word 4} (nz : (z,u)≠0) : 0≤D.fibreH z u ∧ D.fibreH z u≤5 := by
  have w := D.fibre_height hk ev ell z u
  have ne : D.word z u≠0 := fun e => nz (D.coords.map_eq_zero_iff.mp e)
  have lo := hd _ (D.word z u).property (fun e => ne (Subtype.ext e))
  change 26≤wt (D.word z u).val at lo
  have cap := top (D.word z u)
  have bit := (D.q z).val_lt; change (D.q z).val<2 at bit
  omega

theorem frequency_cap (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96) (ξ : Word 4) (ne : ξ≠0) :
    (D.group (dotHom ξ)).card ≤ 8 := by
  let l := Binary60.dotLin ξ
  have ln : l≠0 := by
    intro h; exact ne ((dotHom_eq_zero _).mp (AddMonoidHom.ext fun x => DFunLike.congr_fun h x))
  let f := (C.subtype.comp D.rootL).comp l.ker.subtype
  have inj : Function.Injective f := by
    intro a b h
    have e : D.coords (0,a.val)=D.coords (0,b.val) := Subtype.ext h
    exact Subtype.ext (congrArg Prod.snd (D.coords.injective e))
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero ln
  rw [Module.finrank_fin_fun] at dim
  have rank3 : rank f.range=3 := (LinearMap.finrank_range_of_inj inj).trans (by omega)
  have dist : HasMinDistanceAtLeast f.range 28 := by
    rintro _ ⟨x,rfl⟩ hn
    apply D.singular_low hk hd ev ell D.q_zero
    intro eq
    have z : x=0 := Subtype.ext (congrArg Prod.snd eq)
    exact hn (z ▸ f.map_zero)
  have g0 := griesmer f.range 28 dist
  change g (rank f.range) 28≤_ at g0; rw [rank3] at g0
  have off := effective_away (C:=f.range) (D.group (dotHom ξ)) (by
    rintro ⟨_,x,rfl⟩ p hp
    change (D.word 0 x.val).val p=0
    rw [D.eval,(Finset.mem_filter.mp hp).2,map_zero,zero_add]
    exact x.property)
  norm_num [g] at g0; omega

theorem full_height_sums (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val)
    (ell : delta C=96) (m : (D.group 0).card=0) (z : Word 4) :
    ∑ u,D.fibreH z u=if D.q z=0 then 2 else 10 := by
  have e : D.group 0=∅ := Finset.card_eq_zero.mp m
  rw [D.height_sum_frame hk ev ell,m]; simp only [constCount,e,Finset.sum_empty]
  exact (by decide : ∀ b : F,(2-2*(0:ℤ)+4*(0:ℕ)+8*b.val)=(if b=0 then 2 else 10)) _

end Binary57.Chart
