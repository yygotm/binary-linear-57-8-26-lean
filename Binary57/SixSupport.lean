import Binary57.Supports
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (supp mem_supp)
open scoped BigOperators Classical
set_option maxRecDepth 4096

abbrev DualPair (V : Type*) [AddCommGroup V] [Module F V] := V →ₗ[F] Module.Dual F V

private theorem kernel_pfaffian (L : DualPair (Word 6)) (inj : Function.Injective L)
    (l : Module.Dual F (Word 6)) (hn : l≠0) :
    ∃ a : l.ker, ∃ b : l.ker, ∃ c : l.ker, ∃ d : l.ker,
      L a b*L c d + L a c*L b d + L a d*L b c ≠ 0 := by
  let H := l.ker
  have dimV : Module.finrank F (Word 6)=6 := Module.finrank_fin_fun F
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  change Module.finrank F H+1=Module.finrank F (Word 6) at hdim
  have ann := Subspace.finrank_add_finrank_dualAnnihilator_eq H
  have adim : Module.finrank F H.dualAnnihilator = 1 := by omega
  have pair : ∃ a : H, ∃ b : H,L a b ≠ 0 := by
    by_contra! h
    have le : (L.comp H.subtype).range ≤ H.dualAnnihilator := by
      rintro _ ⟨x,rfl⟩
      exact (H.mem_dualAnnihilator _).mpr fun y hy => h x ⟨y,hy⟩
    have hi : Function.Injective (L.comp H.subtype) := inj.comp H.subtype_injective
    have r := LinearMap.finrank_range_of_inj (f:=L.comp H.subtype) hi
    have z := Submodule.finrank_mono le
    omega
  obtain ⟨a,b,hab⟩ := pair
  have one : L a b=1 := (by decide : ∀ v : F,v≠0 → v=1) _ hab
  by_contra! h
  let J := ((L a.val).comp H.subtype).prod ((L b.val).comp H.subtype)
  have rJ := J.finrank_range_add_finrank_ker
  have upper := Submodule.finrank_le J.range
  have two : Module.finrank F (F × F)=2 := by simp
  let A := L.comp (H.subtype.comp J.ker.subtype)
  have injA : Function.Injective A := inj.comp (H.subtype_injective.comp J.ker.subtype_injective)
  have le : A.range ≤ H.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    apply (H.mem_dualAnnihilator _).mpr
    intro y hy
    have e := h a b x.val ⟨y,hy⟩
    have hx : (L a.val x.val.val,L b.val x.val.val)=(0,0) := x.property
    have f := congrArg Prod.fst hx
    have g := congrArg Prod.snd hx
    change L a.val x.val.val=0 at f
    change L b.val x.val.val=0 at g
    change L x.val.val y=0
    simpa only [one,one_mul,f,g,mul_zero,zero_mul,add_zero] using e
  have z := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj injA] at z
  omega

 

theorem six_support {f : Word 6 → F} (deg : degreeLE 4 f) (origin : f 0=1)
    (L : DualPair (Word 6)) (inj : Function.Injective L)
    (pf : ∀ a b c d x, diff d (diff c (diff b (diff a f))) x =
       L a b*L c d + L a c*L b d + L a d*L b c) :
    8 ≤ (supp f).card := by
  let S := (supp f).erase 0
  let U := Submodule.span F (S : Set (Word 6))
  have dimV : Module.finrank F (Word 6)=6 := Module.finrank_fin_fun F
  have upper : Module.finrank F U ≤ S.card := by
    simpa [U] using (finrank_span_le_card (R:=F) (S : Set (Word 6)))
  have orig : (0 : Word 6) ∈ supp f := mem_supp.mpr (by rw [origin]; decide)
  have size : S.card+1=(supp f).card := Finset.card_erase_add_one orig
  have par := support_even deg (by decide)
  by_contra! low
  have small : U<⊤ := Submodule.lt_top_of_finrank_lt_finrank (by omega)
  obtain ⟨l,hn,le⟩ := U.exists_le_ker_of_lt_top small
  obtain ⟨a,b,c,d,ne⟩ := kernel_pfaffian L inj l hn
  obtain ⟨x,hx⟩ : ∃ x,l x≠0 := by by_contra! h; exact hn (LinearMap.ext h)
  have van : ∀ y,l y≠0 → f y=0 := by
    intro y hy
    by_contra nf
    have nz : y≠0 := by rintro rfl; exact hy (map_zero _)
    have mem : y ∈ S := Finset.mem_erase.mpr ⟨nz,mem_supp.mpr nf⟩
    exact hy (le (Submodule.subset_span mem))
  have step (v : l.ker) (g : Word 6 → F) (hg : ∀ y,l y≠0 → g y=0) :
      ∀ y,l y≠0 → diff v.val g y=0 := by
    intro y hy
    rw [diff,hg y hy,hg (y+v.val) (by simpa only [map_add,show l v.val=0 from v.property,add_zero] using hy),sub_zero]
  have zero := step d _ (step c _ (step b _ (step a f van))) x hx
  exact ne ((pf _ _ _ _ _).symm.trans zero)

end Binary57
