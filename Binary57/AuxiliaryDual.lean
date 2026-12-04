import Binary57.AuxRankFourWalsh
import Binary57.ThirteenZeroProfile
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary60.Low (addDeg constDeg)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
variable {C:BinaryCode 57} (D:Chart C 6 2)

private theorem full_polar (g:Word 6→F) (dg:degreeLE 2 g)
    (w:mass g=28 ∨ mass g=36) : Function.Surjective (polarMap dg) := by
  let A:=polarMap dg
  have G:(∑ x,sign (g x))=64-2*(mass g:ℤ):=by
    have f:=signed_weight g
    rw [show (∑ x,((g x).val:ℤ))=(mass g:ℤ) from (Nat.cast_sum _ _).symm] at f
    exact f
  have s:=gauss_squared (hasPolar_of_degree dg)
  rw [G] at s
  have sx:(64-2*(mass g:ℤ))^2=64:=by rcases w with w|w <;> rw [w] <;> decide
  rw [sx] at s
  have power:(2:ℤ)^(12-Module.finrank F A.range)=64:=(s.resolve_left (by decide)).symm
  have dim:Module.finrank F (Word 6)=6:=Module.finrank_fin_fun F
  have lo:Module.finrank F A.range≤6:=(Submodule.finrank_le A.range).trans (le_of_eq dim)
  have test (r:ℕ) (hi:r≤6) (e:(2:ℤ)^(12-r)=64):r=6:=by
    interval_cases r <;> first | decide | norm_num at e
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ((test _ lo power).trans dim.symm))

private theorem transport_dual_walsh (g:Word 6→F) (dg:degreeLE 2 g)
    (E:Word 6≃ₗ[F] Word 6) (eq:∀ x,polarMap dg (E x)=D.phaseVector x) (x:Word 6) :
    D.FT (fun y=>sign (g y)) x=(64-2*(mass g:ℤ))*sign (g (E x)+g 0) := by
  let a:=E x
  have row (y:Word 6):sign (g y)*D.pk x y=sign (g (y+a))*sign (g a+g 0):=by
    have z:g (y+a)+(g a+g 0)=g y+D.quotientPair x y:=by
      have p:=hasPolar_of_degree dg y a
      change g (y+a)=g y+(g a+g 0)+dot y (polarMap dg a) at p
      rw [show polarMap dg a=D.phaseVector x from eq x,D.phaseVector_rule] at p
      rw [p]
      have aa:=CharTwo.add_self_eq_zero (g a)
      have bb:=CharTwo.add_self_eq_zero (g 0)
      linear_combination aa+bb
    rw [pk,←sign_add,←sign_add,z]
  simp only [FT,row,←Finset.sum_mul]
  rw [show (∑ y:Word 6,sign (g (y+a)))=(∑ y:Word 6,sign (g y)) from
    Equiv.sum_comp (Equiv.addRight a) (fun y=>sign (g y))]
  have w:=signed_weight g
  rw [show (∑ y,((g y).val:ℤ))=(mass g:ℤ) from (Nat.cast_sum _ _).symm] at w
  rw [w]
  rfl

private theorem transport_dual_polar (g:Word 6→F) (dg:degreeLE 2 g)
    (E:Word 6≃ₗ[F] Word 6) (eq:∀ x,polarMap dg (E x)=D.phaseVector x) (x y:Word 6) :
    g (E (x+y))+g 0=(g (E x)+g 0)+(g (E y)+g 0)+D.quotientPair y (E x) := by
  have h:=hasPolar_of_degree dg (E x) (E y)
  change g (E x+E y)=g (E x)+(g (E y)+g 0)+dot (E x) (polarMap dg (E y)) at h
  rw [eq y,D.phaseVector_rule] at h
  rw [map_add,h]
  abel

theorem same_mass_dual (hr:Module.finrank F (radical C)=2)
    (g:Word 6→F) (dg:degreeLE 2 g) (w:mass g=28 ∨ mass g=36) :
    ∃ (E:Word 6≃ₗ[F] Word 6) (Q:Word 6→F),
      (∀ x,Q x=g (E x)+g 0) ∧
      (∀ x,D.FT (fun y=>sign (g y)) x=(64-2*(mass g:ℤ))*sign (Q x)) ∧
      (∀ x y,Q (x+y)=Q x+Q y+D.quotientPair y (E x)) := by
  let A:=polarMap dg
  have onto:Function.Surjective A:=full_polar g dg w
  let J:Word 6≃ₗ[F] Word 6:=LinearEquiv.ofBijective A ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
  let E:Word 6≃ₗ[F] Word 6:=(D.phaseVectorEquiv hr).trans J.symm
  have Eeq (x:Word 6):polarMap dg (E x)=D.phaseVector x:=by
    change J (J.symm (D.phaseVector x))=D.phaseVector x
    exact J.apply_symm_apply _
  let Q (x:Word 6):F:=g (E x)+g 0
  exact ⟨E,Q,fun _=>rfl,D.transport_dual_walsh g dg E Eeq,D.transport_dual_polar g dg E Eeq⟩

theorem evaluation_from_walsh (hr:Module.finrank F (radical C)=2)
    (g:Word 6→F) (x:Word 6) (nz:x≠0):
    4*D.multEval (fun y=>((g y).val:ℤ)) x=2*(mass g:ℤ)+D.FT (fun y=>sign (g y)) x := by
  have t:=D.mult_eval_bits (fun y=>((g y).val:ℤ)) x
  have r:(∑ y,((g y).val:ℤ))=(mass g:ℤ):=(Nat.cast_sum _ _).symm
  rw [r] at t
  have row (y:Word 6):2*(((g y).val:ℤ)*D.pk x y)=D.pk x y-sign (g y)*D.pk x y:=by
    have a := (by decide : ∀ z:F,2*(z.val:ℤ)=1-sign z) (g y)
    linear_combination D.pk x y*a
  have e:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun y _=>row y)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,D.plane_orthogonal hr,if_neg nz] at e
  change 2*D.FT (fun y=>((g y).val:ℤ)) x=0-D.FT (fun y=>sign (g y)) x at e
  omega

theorem thirteen_36_eval_fourier (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (hf:full C)
    (m:D.nConst=13) (zero:D.markSum=0) (w:mass (D.auxG 6)=36) :
    ∃ (E:Word 6≃ₗ[F] Word 6) (Q:Word 6→F),
      (∀ x,Q x=(D.auxG 6) (E x)+(D.auxG 6) 0) ∧
      (∀ x y,Q (x+y)=Q x+Q y+D.quotientPair y (E x)) ∧
      (∀ x,D.FT (fun y=>sign (D.auxG 6 y)) x=(-8)*sign (Q x)) ∧
      (∀ x:Word 6,x≠0 → D.multEval D.excess x=
        4+2*((D.qBase x).val:ℤ)-2*((Q x).val:ℤ)+4*D.planeMarkMass x) := by
  obtain ⟨E,Q,form,signs,polar⟩:=D.same_mass_dual hr _ (D.aux_quadratic ev 6) (Or.inr w)
  refine ⟨E,Q,form,polar,fun x=>?_,fun x nz=>?_⟩
  · rw [signs,w]
    norm_num
  · have t:=(D.thirteen_zero_spectrum hk ev br hr hf m zero).2 x nz
    rw [D.eval_decomposition hk ev br hr 6 m] at t
    have e:=D.evaluation_from_walsh hr (D.auxG 6) x nz
    rw [w,signs x,w] at e
    have s:= (by decide : ∀ x:F,sign x=1-2*(x.val:ℤ)) (Q x)
    rw [s] at e
    omega

theorem thirteen_36_eval (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (hf:full C)
    (m:D.nConst=13) (zero:D.markSum=0) (w:mass (D.auxG 6)=36) :
    ∃ (E:Word 6≃ₗ[F] Word 6) (Q:Word 6→F),
      (∀ x,Q x=(D.auxG 6) (E x)+(D.auxG 6) 0) ∧
      (∀ x y,Q (x+y)=Q x+Q y+D.quotientPair y (E x)) ∧
      (∀ x:Word 6,x≠0 → D.multEval D.excess x=
        4+2*((D.qBase x).val:ℤ)-2*((Q x).val:ℤ)+4*D.planeMarkMass x) := by
  obtain ⟨E,Q,f,p,_,e⟩:=D.thirteen_36_eval_fourier hk ev br hr hf m zero w
  exact ⟨E,Q,f,p,e⟩
end Binary57.Chart
