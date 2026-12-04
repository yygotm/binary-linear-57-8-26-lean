import Binary57.GoodSet
import Binary57.SymplecticBasis
import Binary57.PairKernel
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic Symplectic
open Binary60.Low (supp)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {C:BinaryCode 57}

 

structure GoodSection (c:C) where
  J : Word 6 →ₗ[F] C
  peel : C →ₗ[F] Word 6
  left : ∀ x,peel (J x)=x
  kernel_c : peel c=0
  perp : ∀ x,dot (J x).val c.val=0
  B : DualPair (Word 6)
  form : ∀ x y,B x y=dot (J x).val (J y).val
  injB : Function.Injective B

private theorem make_section (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (p:PairData (polarMap C)) (ib:Function.Injective (polarMap C)) : Nonempty (GoodSection p.a) := by
  let B:=polarMap C
  have sym (x y:C) : B x y=B y x := dot_comm _ _
  have alt (x:C) : B x x=0 := alternating ev _
  let K:Submodule F C:=p.proj.ker
  letI : Module.Free F K := Module.Free.of_divisionRing F K
  let D:=p.split alt sym
  have d:=D.finrank_eq
  change Module.finrank F ((F×F)×K)=Module.finrank F C at d
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,show Module.finrank F C=8 from hk] at d
  obtain ⟨E⟩ : Nonempty (Word 6 ≃ₗ[F] K) := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
  let J:=K.subtype.comp E.toLinearMap
  let I:=E.symm.toLinearMap.comp ((LinearMap.snd F (F×F) K).comp D.symm.toLinearMap)
  have jword (x:Word 6) : D ((0,0),E x)=J x := by
    change p.plane (0:F×F)+(E x).val=(E x).val
    rw [map_zero,zero_add]
  have cword : D ((1,0),0)=p.a := by
    change (1:F) • p.a+(0:F) • p.b+(0:K).val=p.a; simp
  let G:=restrictPair B K
  let Q : DualPair (Word 6) := (LinearMap.dualMap E.toLinearMap).comp (G.comp E.toLinearMap)
  have qi : Function.Injective Q := by
    intro x y h; apply E.injective; apply p.nondegenerate alt sym ib
    exact (LinearMap.dualMap_injective_of_surjective (f:=E.toLinearMap) E.surjective) h
  refine ⟨⟨J,I,?_,?_,?_,Q,?_,qi⟩⟩
  · intro x; rw [←jword]; change E.symm (D.symm (D ((0,0),E x))).2=x
    rw [D.symm_apply_apply,E.symm_apply_apply]
  · rw [←cword]; change E.symm (D.symm (D ((1,0),(0:K)))).2=0
    rw [D.symm_apply_apply,map_zero]
  · intro x; exact p.kernel_perp (E x)
  · intro x y; exact dot_comm _ _

theorem good_section {c:C} (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=0)
    (good:GoodWord c) : Nonempty (GoodSection c) := by
  have inj := LinearMap.ker_eq_bot.mp ((polar_ker C).trans (Submodule.finrank_eq_zero.mp hr))
  have nz : polarMap C c≠0 := fun h => good_nonzero good (inj (h.trans (map_zero _).symm))
  obtain ⟨b,ne⟩ : ∃ b:C,polarMap C c b≠0 := by by_contra! z; exact nz (LinearMap.ext z)
  exact make_section hk ev ⟨c,b,(Binary60.Low.bitCases _).resolve_left ne⟩ inj

theorem GoodSection.eight {c:C} (S:GoodSection c) (ev:∀ x:C,2∣wt x.val) :
    8≤(supp (fun z:Word 6=>heightParity (S.J z).val)).card := by
  refine six_support ?_ ?_ S.B S.injB ?_
  · change degreeLE 4 ((fun y:C => heightParity y.val) ∘ S.J.toAddMonoidHom)
    exact degree_precomp 4 _ _ (height_degree ev)
  · rw [map_zero]; norm_num [heightParity,height,halfBit]; decide
  · intro a b c d x
    have e:=fourth_polarization ev (S.J a) (S.J b) (S.J c) (S.J d) (S.J x)
    simp only [diff,map_add,S.form]; simp only [diff] at e; exact e
end Binary57.Marks
